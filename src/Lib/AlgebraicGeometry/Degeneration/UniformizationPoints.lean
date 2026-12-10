module

public import Lib.AlgebraicGeometry.Degeneration.ThetaFourierBasis
public import Lib.AlgebraicGeometry.Degeneration.UniformizationAutomorphy
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCore
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreAux
import Lib.AlgebraicGeometry.Degeneration.ParallelogramBoxTrivialize
import Lib.AlgebraicGeometry.Degeneration.ProjectiveMorphGlue
import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreBase
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Global Uniformization Sections, Automorphy Factor, and Symmetric Box Morphisms -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section SymmSquaring

private lemma polyannulusWeight_symmBox_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ) (n : Fin g → ℤ) :
    polyannulusWeight (symmBox q hq0 hq1 g N).ρ (symmBox q hq0 hq1 g N).R (fun i ↦ 2 * n i) =
      polyannulusWeight (symmBox q hq0 hq1 g (2 * N)).ρ (symmBox q hq0 hq1 g (2 * N)).R n := by
  simp only [polyannulusWeight, symmBox, boxRadii]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnonneg : (0 ≤ 2 * n i) ↔ (0 ≤ n i) := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  simp only [hnonneg]; split_ifs <;> · rw [← zpow_mul, ← zpow_mul]; congr 1; push_cast; ring

open Classical in
/-- Squaring algebra map `f(X) ↦ f(X²)` from `symmBox q (2*N)` to `symmBox q N`. -/
def symmSqAlgHom {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ) :
    Polyannulus K g (symmBox q hq0 hq1 g (2 * N)) →ₐ[K] Polyannulus K g (symmBox q hq0 hq1 g N) :=
  let toFun (f : Polyannulus K g (symmBox q hq0 hq1 g (2 * N))) : Polyannulus K g (symmBox q hq0 hq1 g N) :=
    { coeff := fun m ↦ if _h : ∀ i, 2 ∣ m i then f.coeff (fun i ↦ m i / 2) else 0
      tendsto_zero := Metric.tendsto_nhds.mpr fun ε hε ↦ by
        filter_upwards [((f.finite_norm_coeff_mul_weight_ge hε).image (fun n i ↦ 2 * n i)).compl_mem_cofinite] with m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
          (polyannulusWeight_pos (symmBox q hq0 hq1 g N).pos (symmBox q hq0 hq1 g N).le m).le)]
        by_cases hdvd : ∀ i, 2 ∣ m i
        · simp only [hdvd]
          let n : Fin g → ℤ := fun i ↦ m i / 2
          have hmn : (fun i ↦ 2 * n i) = m := funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
          rw [← hmn, polyannulusWeight_symmBox_two]
          by_contra hge
          exact hm ⟨n, by simpa [n] using not_lt.mp hge, hmn⟩
        · simp only [hdvd, ↓reduceDIte, norm_zero, zero_mul]; exact hε }
  have hmon (m : Fin g → ℤ) (c : K) :
      toFun (Polyannulus.monomial _ m c) = Polyannulus.monomial (symmBox q hq0 hq1 g N) (fun i ↦ 2 * m i) c := by
    refine Polyannulus.ext fun n ↦ ?_
    change (if _h : ∀ i, 2 ∣ n i then (Polyannulus.monomial _ m c).coeff (fun i ↦ n i / 2) else 0) = _
    simp only [Polyannulus.monomial_coeff]
    by_cases hn : n = fun i ↦ 2 * m i
    · subst hn; simp [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    · simp only [hn, ↓reduceIte]; split_ifs with hdvd heq
      · exact absurd (funext fun i ↦ by rw [← heq]; exact (Int.mul_ediv_cancel' (hdvd i)).symm) hn
      · rfl
      · rfl
  Polyannulus.boundedAlgHom toFun
    (fun f h ↦ Polyannulus.ext fun m ↦ by simp only [toFun, Polyannulus.add_coeff]; split_ifs <;> simp)
    (fun c f ↦ Polyannulus.ext fun m ↦ by simp only [toFun, Polyannulus.smul_coeff]; split_ifs <;> simp)
    (fun f ↦ Polyannulus.norm_le_iff.mpr fun m ↦ by
      change ‖if _h : ∀ i, 2 ∣ m i then f.coeff (fun i ↦ m i / 2) else 0‖ * _ ≤ _
      split_ifs with hdvd
      · let n : Fin g → ℤ := fun i ↦ m i / 2
        have hmn : (fun i ↦ 2 * n i) = m := funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
        rw [← hmn, polyannulusWeight_symmBox_two]
        simpa [n, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)] using Polyannulus.norm_coeff_mul_weight_le f n
      · rw [norm_zero, zero_mul]; exact norm_nonneg f)
    (by rw [← Polyannulus.monomial_zero_one, hmon, show (fun i : Fin g ↦ 2 * (0 : Fin g → ℤ) i) = 0 from funext fun _ ↦ mul_zero _,
      Polyannulus.monomial_zero_one])
    (fun m₁ m₂ c₁ c₂ ↦ by rw [Polyannulus.monomial_mul, hmon, hmon, hmon, Polyannulus.monomial_mul]; congr 1; funext i; simp [mul_add])

open Classical in
private lemma symmSqAlgHom_coeff {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ)
    (f : Polyannulus K g (symmBox q hq0 hq1 g (2 * N))) (m : Fin g → ℤ) :
    (symmSqAlgHom hq0 hq1 N f).coeff m = if _h : ∀ i, 2 ∣ m i then f.coeff (fun i ↦ m i / 2) else 0 := rfl

private lemma symmSqAlgHom_monomial {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ) (m : Fin g → ℤ) (c : K) :
    symmSqAlgHom hq0 hq1 N (Polyannulus.monomial _ m c) = Polyannulus.monomial (symmBox q hq0 hq1 g N) (fun i ↦ 2 * m i) c := by
  classical
  refine Polyannulus.ext fun n ↦ ?_
  rw [symmSqAlgHom_coeff]; simp only [Polyannulus.monomial_coeff]
  by_cases hn : n = fun i ↦ 2 * m i
  · subst hn; simp [Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  · simp only [hn, ↓reduceIte]; split_ifs with hdvd heq
    · exact absurd (funext fun i ↦ by rw [← heq]; exact (Int.mul_ediv_cancel' (hdvd i)).symm) hn
    · rfl
    · rfl

private lemma eval_symmSqAlgHom {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ) (x : Fin g → Kˣ)
    (hx : ∀ i, (symmBox q hq0 hq1 g N).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (symmBox q hq0 hq1 g N).R i)
    (hx2 : ∀ i, (symmBox q hq0 hq1 g (2 * N)).ρ i ≤ ‖((x i ^ 2 : Kˣ) : K)‖ ∧ ‖((x i ^ 2 : Kˣ) : K)‖ ≤ (symmBox q hq0 hq1 g (2 * N)).R i)
    (f : Polyannulus K g (symmBox q hq0 hq1 g (2 * N))) :
    Polyannulus.eval (symmBox q hq0 hq1 g N) x hx (symmSqAlgHom hq0 hq1 N f) =
      Polyannulus.eval (symmBox q hq0 hq1 g (2 * N)) (fun i ↦ x i ^ 2) hx2 f := by
  classical
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  rw [zero_add]; have hfin := f.finite_norm_coeff_mul_weight_ge hε; let s := hfin.toFinset
  let fs := ∑ m ∈ s, Polyannulus.monomial (symmBox q hq0 hq1 g (2 * N)) m (f.coeff m)
  have hbd_sub : ‖f - fs‖ ≤ ε := Polyannulus.norm_le_iff.mpr fun m ↦ by
    have hsum : fs.coeff m = if m ∈ s then f.coeff m else 0 := by
      dsimp [fs]; induction s using Finset.induction_on with
      | empty => simp | insert a t ha ih => rw [Finset.sum_insert ha, Polyannulus.add_coeff, ih, Polyannulus.monomial_coeff]; split_ifs <;> simp_all
    rw [Polyannulus.sub_coeff, hsum]; split_ifs with hm
    · simp [hε.le]
    · rw [sub_zero]; exact le_of_lt (not_le.mp fun hge ↦ hm (hfin.mem_toFinset.mpr hge))
  have hfs_eq : Polyannulus.eval (symmBox q hq0 hq1 g N) x hx (symmSqAlgHom hq0 hq1 N fs) =
      Polyannulus.eval (symmBox q hq0 hq1 g (2 * N)) (fun i ↦ x i ^ 2) hx2 fs := by
    simp only [fs, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [symmSqAlgHom_monomial, Polyannulus.eval_monomial, Polyannulus.eval_monomial]; congr 2; exact Units.ext <| by
      simp only [evalChar, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm (2 : ℤ) (m i), zpow_mul, zpow_two, sq, mul_zpow]
  have heq : Polyannulus.eval _ x hx (symmSqAlgHom hq0 hq1 N f) - Polyannulus.eval _ (fun i ↦ x i ^ 2) hx2 f =
      Polyannulus.eval _ x hx (symmSqAlgHom hq0 hq1 N (f - fs)) - Polyannulus.eval _ (fun i ↦ x i ^ 2) hx2 (f - fs) := by simp only [map_sub, hfs_eq]; abel
  have hsq_bd : ‖symmSqAlgHom hq0 hq1 N (f - fs)‖ ≤ ‖f - fs‖ := Polyannulus.norm_le_iff.mpr fun m ↦ by
    rw [symmSqAlgHom_coeff]; split_ifs with hdvd
    · let n : Fin g → ℤ := fun i ↦ m i / 2; have hmn : (fun i ↦ 2 * n i) = m := funext fun i ↦ Int.mul_ediv_cancel' (hdvd i)
      rw [← hmn, polyannulusWeight_symmBox_two]
      simpa [n, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)] using Polyannulus.norm_coeff_mul_weight_le (f - fs) n
    · rw [norm_zero, zero_mul]; exact norm_nonneg _
  rw [heq, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((Polyannulus.norm_eval_le _ x hx _).trans (hsq_bd.trans hbd_sub)) ((norm_neg _).trans_le ((Polyannulus.norm_eval_le _ (fun i ↦ x i ^ 2) hx2 _).trans hbd_sub)))

end SymmSquaring

section SeparatedAndGlue

lemma eq_of_eval_unitSeq_eq {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {g : ℕ} {r : PolyannulusRadii g} (hr : PolyannulusRadii.unit g ≤ r)
    (A : Over (Spec (CommRingCat.of K))) [IsSeparated A.hom] (φ₁ φ₂ : Spec (CommRingCat.of (Polyannulus K g r)) ⟶ A.left)
    (hφ₁ : φ₁ ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K (Polyannulus K g r))))
    (hφ₂ : φ₂ ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap K (Polyannulus K g r))))
    (heval : ∀ n : Fin g → ℕ, let x := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i)
      let hx : ∀ i, r.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r.R i := fun i ↦ ⟨(hr i).1.trans (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).le.trans (hr i).2⟩
      Spec.map (CommRingCat.ofHom (Polyannulus.eval r x hx).toRingHom) ≫ φ₁ = Spec.map (CommRingCat.ofHom (Polyannulus.eval r x hx).toRingHom) ≫ φ₂) : φ₁ = φ₂ := by
  let R := Polyannulus K g r; have : IsClosedImmersion (Limits.pullback.diagonal A.hom) := inferInstance
  let eq_mor := Limits.pullback.lift φ₁ φ₂ (hφ₁.trans hφ₂.symm); let Z := Limits.pullback eq_mor (Limits.pullback.diagonal A.hom)
  let inc : Z ⟶ Spec (CommRingCat.of R) := Limits.pullback.fst eq_mor (Limits.pullback.diagonal A.hom)
  have hinc_closed : IsClosedImmersion inc := MorphismProperty.of_isPullback (IsPullback.of_hasPullback eq_mor (Limits.pullback.diagonal A.hom)).flip inferInstance
  have hinc_eq : inc ≫ φ₁ = inc ≫ φ₂ := by
    have hfst : inc ≫ eq_mor = Limits.pullback.snd eq_mor (Limits.pullback.diagonal A.hom) ≫ Limits.pullback.diagonal A.hom := Limits.pullback.condition
    have h1 := congrArg (· ≫ Limits.pullback.fst A.hom A.hom) hfst; have h2 := congrArg (· ≫ Limits.pullback.snd A.hom A.hom) hfst
    simp only [Category.assoc, eq_mor, Limits.pullback.lift_fst, Limits.pullback.lift_snd, Limits.pullback.diagonal_fst, Limits.pullback.diagonal_snd, Category.comp_id] at h1 h2
    exact h1.trans h2.symm
  have hker : inc.ker ≤ Scheme.Hom.ker (𝟙 (Spec (CommRingCat.of R))) := by
    refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun _ : Unit ↦ ⟨⊤, isAffineOpen_top _⟩) iSup_const fun _ s hs ↦ ?_
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hs ⊢; change (Scheme.Hom.app (𝟙 (Spec (CommRingCat.of R))) ⊤).hom s = 0
    have hs' : (inc.app ⊤).hom s = 0 := hs; let r_el : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom s
    suffices hr0 : r_el = 0 by
      have hs0 : s = 0 := by
        rw [← Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R)) s]; change (Scheme.ΓSpecIso (.of R)).inv r_el = _; rw [hr0, map_zero]
      rw [hs0]; rfl
    refine Polyannulus.restrict_injective hr ?_; rw [map_zero]
    refine polyannulus_eq_zero_of_eval_unit_seq_zero ϖ hϖ0 hϖ1 _ fun n ↦ ?_
    let x := fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i)
    have hxr : ∀ i, r.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r.R i := fun i ↦ ⟨(hr i).1.trans (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).le.trans (hr i).2⟩
    let x_pt := Spec.map (CommRingCat.ofHom (Polyannulus.eval (K := K) (L := K) r x hxr).toRingHom)
    let y_lift : Spec (CommRingCat.of K) ⟶ Z := Limits.pullback.lift x_pt (x_pt ≫ φ₁) (Limits.pullback.hom_ext (by simp [eq_mor]) (by simp [eq_mor]; exact (heval n).symm))
    have hy_fac : y_lift ≫ inc = x_pt := Limits.pullback.lift_fst _ _ _
    have hx_zero : (x_pt.appTop).hom s = 0 := by
      rw [← hy_fac, Scheme.Hom.comp_appTop]; change (y_lift.appTop).hom ((inc.appTop).hom s) = 0
      rw [show (inc.appTop).hom s = 0 from hs', map_zero]
    rw [Polyannulus.eval_restrict]
    have hnat : (Scheme.ΓSpecIso (.of R)).inv ≫ x_pt.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom (Polyannulus.eval (K := K) (L := K) r x hxr).toRingHom := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    have heval_s := congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f r_el) hnat; dsimp [x_pt] at heval_s; rw [← heval_s]
    change (Scheme.ΓSpecIso (.of K)).hom ((x_pt.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv r_el)) = 0
    have hinv_r : (Scheme.ΓSpecIso (.of R)).inv r_el = s := Iso.hom_inv_id_apply _ _; rw [hinv_r, hx_zero, map_zero]
  let inc_inv := IsClosedImmersion.lift inc (𝟙 (Spec (CommRingCat.of R))) hker
  calc φ₁ = (inc_inv ≫ inc) ≫ φ₁ := by rw [IsClosedImmersion.lift_fac, Category.id_comp]
    _ = inc_inv ≫ (inc ≫ φ₁) := Category.assoc _ _ _
    _ = inc_inv ≫ (inc ≫ φ₂) := by rw [hinc_eq]
    _ = (inc_inv ≫ inc) ≫ φ₂ := (Category.assoc _ _ _).symm
    _ = φ₂ := by rw [IsClosedImmersion.lift_fac, Category.id_comp]

end SeparatedAndGlue

section PointsWitness

/-- Complete uniformization data over `F₁ / E`, bundling the Tate torus morphism, period lattice,
global entire Laurent sections `F_laurent`, ample automorphy factor `a`, and glued symmetric-box
morphisms `u_symm` with `[2]` doubling compatibility. -/
structure UniformizationPointsWitness (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ}
    (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] {κ : Type} [Fintype κ]
    (L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (M_tor : ℕ) (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [Algebra E F₁] [NormedAlgebra (DVRFrac V E) F₁] extends
    UniformizationCoreWitness (g := g) V E 𝒜 L_E M_tor F₁ where
  F_laurent : κ → EntireLaurent F₁ g
  a : EntireAutomorphyFactor F₁ g u_F₁.ker
  ha_ample : a.IsAmple
  ha_inj : Function.Injective a.φ
  hF_mem : ∀ j, F_laurent j ∈ ThetaSpace a
  hF_span : ∀ N : ℕ, 1 ≤ N →
    Ideal.span (Set.range fun j ↦ (F_laurent j).toPolyannulus
      (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by have := hm_rat; positivity)) g N)) = ⊤
  hF_coords : ∀ x : Fin g → F₁ˣ,
    (L_E.pull (Limits.pullback.fst ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (Spec.algebraMap E F₁))).IsHomogeneousCoords
      (u_F₁ x).left (fun j ↦ EntireLaurent.eval x (F_laurent j))
  hF_cross : ∀ (y : u_F₁.ker) (j₁ j₂ : κ),
    EntireLaurent.translate y.1 (F_laurent j₁) * F_laurent j₂ = EntireLaurent.translate y.1 (F_laurent j₂) * F_laurent j₁
  u_symm : ∀ N : ℕ, 1 ≤ N →
    (Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ)))
      (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by have := hm_rat; positivity)) g N))) ⟶
      (Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜))
  hu_symm_coords : ∀ (N : ℕ) (hN : 1 ≤ N) (B : Type) [CommRing B]
    (ψ : Polyannulus F₁ g (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ)))
      (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by have := hm_rat; positivity)) g N) →+* B),
    (L_E.pull (Limits.pullback.fst ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom (Spec.algebraMap E F₁))).IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom ψ) ≫ (u_symm N hN).left) (fun j ↦ ψ ((F_laurent j).toPolyannulus _))
  hu_symm_eval : ∀ (N : ℕ) (hN : 1 ≤ N) (x : Fin g → F₁ˣ)
    (hx : ∀ i, (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _)
        (Real.rpow_lt_one hϖ0.le hϖ1 (by have := hm_rat; positivity)) g N).ρ i ≤ ‖(x i : F₁)‖ ∧
      ‖(x i : F₁)‖ ≤ (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _)
        (Real.rpow_lt_one hϖ0.le hϖ1 (by have := hm_rat; positivity)) g N).R i),
    Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) _ x hx).toRingHom) ≫ (u_symm N hN).left = (u_F₁ x).left
  hu_symm_double : ∀ (N : ℕ) (hN : 1 ≤ N),
    specOver (K := F₁) (symmSqAlgHom (K := F₁) (Real.rpow_pos_of_pos hϖ0 _)
      (Real.rpow_lt_one hϖ0.le hϖ1 (by have := hm_rat; positivity)) N) ≫ u_symm (2 * N) (by omega) =
      u_symm N hN ≫ (𝟙 _ * 𝟙 _)

/-- Constructs global uniformization data `(F₁, π_box, u_F₁, b, F_laurent, a, u_symm)` over a
finite extension `F₁ / E` of `DVRFrac V E`. -/
theorem exists_uniformization_points
    (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Finite (IsLocalRing.ResidueField V)]
    [Field E] [Algebra V E] [IsFractionRing V E] [CharZero E]
    {g : ℕ} (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] [IsSeparated 𝒜.hom] [Smooth 𝒜.hom]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)]
    [SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom]
    (ϖ : V) (hϖ : Irreducible ϖ)
    (j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
      (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜)
    [IsOpenImmersion j.left] [IsMonHom j] {κ : Type} [Fintype κ]
    (L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (hL_E : L_E.IsProjEmbedding ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom)
    (hpar_E : ∀ ⦃T : Over (Spec (CommRingCat.of E))⦄ (x y : T ⟶ (Over.pullback (Spec.algebraMap V E)).obj 𝒜),
      L_E.picClass.pull (x * y).left + L_E.picClass.pull (x * y⁻¹).left +
        2 • L_E.picClass.pull (1 : T ⟶ (Over.pullback (Spec.algebraMap V E)).obj 𝒜).left =
      2 • (L_E.picClass.pull x.left + L_E.picClass.pull y.left))
    {M_tor : ℕ} (hM_tor : 0 < M_tor) :
    ∃ (F₁ : Type) (_ : NontriviallyNormedField F₁) (_ : IsUltrametricDist F₁) (_ : CompleteSpace F₁)
      (_ : CharZero F₁) (_ : NormedAlgebra (DVRFrac V E) F₁) (_ : Module.Finite (DVRFrac V E) F₁)
      (_ : Algebra E F₁), Nonempty (UniformizationPointsWitness (g := g) V E 𝒜 L_E M_tor F₁) := by
  classical
  obtain ⟨F₁, _, _, _, _, hNA, hFin, _, ⟨W⟩⟩ := exists_uniformization_core_data V E 𝒜 ϖ hϖ j L_E hL_E hM_tor
  let A_E := (Over.pullback (Spec.algebraMap V E)).obj 𝒜
  let A_F₁ := (Over.pullback (Spec.algebraMap E F₁)).obj A_E
  let L_F₁ := L_E.pull (Limits.pullback.fst A_E.hom (Spec.algebraMap E F₁))
  have : IsCommMonObj A_F₁ := ((Over.pullback (Spec.algebraMap E F₁)).mapCommMon.obj ⟨A_E⟩).comm
  have : IsSeparated A_F₁.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback A_E.hom (Spec.algebraMap E F₁))
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback 𝒜.hom (Spec.algebraMap V E)) inferInstance)
  have hL_F₁ : L_F₁.IsProjEmbedding A_F₁.hom := hL_E.of_isPullback (IsPullback.of_hasPullback A_E.hom (Spec.algebraMap E F₁))
  have hpar_F₁ := baseChange_parallelogramLaw (Spec.algebraMap E F₁) A_E L_E hpar_E
  let q := ‖W.ϖ_F₁‖ ^ (1 / (W.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos W.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one W.hϖ0.le W.hϖ1 (by have := W.hm_rat; positivity)
  obtain ⟨F_laurent, hF_span, hF_coords, hF_cross⟩ :=
    exists_entireLaurent_of_parallelogram_box W.ϖ_F₁ W.hϖ0 W.hϖ1 W.hm_rat W.π_box W.hπ_box A_F₁ L_F₁
      hL_F₁.isLinearSystem hpar_F₁ W.u_F₁ W.u_box W.hu_box_eval W.h01
  let a := entireAutomorphyFactorOfProjective W.ϖ_F₁ W.hϖ0 W.hϖ1 W.hm_rat F_laurent hF_span W.u_F₁.ker hF_cross
  have hF_mem := mem_thetaSpace_entireAutomorphyFactorOfProjective W.ϖ_F₁ W.hϖ0 W.hϖ1 W.hm_rat F_laurent hF_span W.u_F₁.ker hF_cross
  obtain ⟨ha_inj, ha_ample⟩ := isAmple_of_projective_entire W.ϖ_F₁ W.hϖ0 W.hϖ1 W.hm_rat F_laurent hF_span
    W.u_F₁.ker W.isPeriodLattice_ker hF_cross A_F₁ L_F₁ hL_F₁ (fun x ↦ (W.u_F₁ x).left) (fun x ↦ (W.u_F₁ x).w)
    hF_coords (fun x hx hu ↦ W.hu_inj_unit x hx (Over.OverMorphism.ext hu))
  let r_u0 := unitBox q hq0 hq1 (0 : Fin g → ℤ)
  have h_u0_2 : r_u0 ≤ symmBox q hq0 hq1 g 2 := unitBox_zero_le_symmBox hq0 hq1 g 2 (by omega)
  have h_unit_u0 : PolyannulusRadii.unit g ≤ r_u0 := fun i ↦ by
    simp only [PolyannulusRadii.unit, r_u0, boxRadii, Pi.zero_apply, zero_add, zpow_one, zpow_zero]; exact ⟨hq1.le, le_rfl⟩
  let F₀ : κ → Polyannulus F₁ g r_u0 := fun k ↦ (F_laurent k).toPolyannulus r_u0
  have hev_toPoly (r : PolyannulusRadii g) (x : Fin g → F₁ˣ) (_hx : ∀ i, r.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r.R i)
      (F : EntireLaurent F₁ g) : Polyannulus.eval (L := F₁) r x _hx (F.toPolyannulus r) = EntireLaurent.eval x F := by
    rw [Polyannulus.eval_apply, EntireLaurent.eval_apply]; rfl
  have hF₀_span : Ideal.span (Set.range F₀) = ⊤ := by
    have h1 := hF_span 1 le_rfl; have hle1 : r_u0 ≤ symmBox q hq0 hq1 g 1 := unitBox_zero_le_symmBox hq0 hq1 g 1 le_rfl
    have hmap := Ideal.map_span (Polyannulus.restrict (K := F₁) hle1).toRingHom (Set.range fun j ↦ (F_laurent j).toPolyannulus _)
    rw [h1, Ideal.map_top, ← Set.range_comp] at hmap
    simpa [F₀, Function.comp_def, show ∀ j, Polyannulus.restrict (K := F₁) hle1 ((F_laurent j).toPolyannulus _) = F₀ j from
      fun _ ↦ Polyannulus.ext fun _ ↦ rfl] using hmap.symm
  obtain ⟨G₂, hG₂_span, hG₂_coords⟩ := W.hL_symm2_triv
  let G₀ : κ → Polyannulus F₁ g r_u0 := fun k ↦ Polyannulus.restrict h_u0_2 (G₂ k)
  have hG₀_span : Ideal.span (Set.range G₀) = ⊤ := by
    have hmap := Ideal.map_span (Polyannulus.restrict (K := F₁) h_u0_2).toRingHom (Set.range G₂)
    rw [hG₂_span, Ideal.map_top, ← Set.range_comp] at hmap; exact hmap.symm
  have hG₀_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus F₁ g r_u0 →+* B),
      L_F₁.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ W.u_box.left) (fun k ↦ ψ (G₀ k)) := fun B _ ψ ↦ by
    have heq := hG₂_coords B (ψ.comp (Polyannulus.restrict (K := F₁) h_u0_2).toRingHom)
    have hmor : Spec.map (CommRingCat.ofHom (ψ.comp (Polyannulus.restrict h_u0_2).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Polyannulus.restrict (W.hr_thick_h.trans W.hr_hle)).toRingHom) ≫ W.u_gF₁.left =
        Spec.map (CommRingCat.ofHom ψ) ≫ W.u_box.left := by
      rw [W.hu_box_eq]; simp only [Over.comp_left, specOver, Over.homMk_left, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
    rwa [hmor] at heq
  have hcross_0 : ∀ j₁ j₂ : κ, F₀ j₁ * G₀ j₂ = F₀ j₂ * G₀ j₁ := fun j₁ j₂ ↦ by
    refine sub_eq_zero.mp (Polyannulus.restrict_injective h_unit_u0 ?_); rw [map_zero]
    refine polyannulus_eq_zero_of_eval_unit_seq_zero W.ϖ_F₁ W.hϖ0 W.hϖ1 _ fun n ↦ ?_
    let x := fun i ↦ unitSeq W.ϖ_F₁ W.hϖ0 W.hϖ1 (n i)
    have hxu : ∀ i, r_u0.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_u0.R i :=
      fun i ↦ ⟨(h_unit_u0 i).1.trans (norm_unitSeq W.ϖ_F₁ W.hϖ0 W.hϖ1 (n i)).ge, (norm_unitSeq W.ϖ_F₁ W.hϖ0 W.hϖ1 (n i)).le.trans (h_unit_u0 i).2⟩
    have hc1 : L_F₁.IsHomogeneousCoords (W.u_F₁ x).left (fun k ↦ Polyannulus.eval r_u0 x hxu (F₀ k)) := by
      simpa only [F₀, hev_toPoly] using hF_coords x
    have hc2 : L_F₁.IsHomogeneousCoords (W.u_F₁ x).left (fun k ↦ Polyannulus.eval r_u0 x hxu (G₀ k)) := by
      rw [← W.hu_box_eval x hxu]; exact hG₀_coords F₁ (Polyannulus.eval r_u0 x hxu).toRingHom
    simpa [map_sub, map_mul, Polyannulus.eval_restrict, sub_eq_zero] using isHomogeneousCoords_cross_mul_eq hc1 hc2 j₁ j₂
  obtain ⟨u₀, hu₀⟩ := exists_unit_of_cross_mul_eq hF₀_span hG₀_span hcross_0
  have hF₀_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus F₁ g r_u0 →+* B),
      L_F₁.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ W.u_box.left) (fun k ↦ ψ (F₀ k)) := fun B _ ψ ↦ by
    have hfun : (fun k ↦ ψ (F₀ k)) = (ψ (u₀ : Polyannulus F₁ g r_u0)) • fun k ↦ ψ (G₀ k) := funext fun k ↦ by rw [hu₀ k, map_mul]; rfl
    rw [hfun]; exact (hG₀_coords B ψ).smul (u₀.isUnit.map ψ)
  have hglue (N : ℕ) (hN : 1 ≤ N) :=
    exists_lift_of_projEmbedding_of_injective_family A_F₁ L_F₁ hL_F₁ (Polyannulus F₁ g (symmBox q hq0 hq1 g N))
      (fun j ↦ (F_laurent j).toPolyannulus (symmBox q hq0 hq1 g N)) (hF_span N hN)
      (I := Unit) (S := fun _ ↦ Polyannulus F₁ g r_u0) (π := fun _ ↦ Polyannulus.restrict (unitBox_zero_le_symmBox hq0 hq1 g N hN))
      (fun r hr ↦ Polyannulus.restrict_injective _ (hr ())) (fun _ ↦ W.u_box.left) (fun _ ↦ W.hu_box_eq ▸ W.u_box.w)
      (fun _ j ↦ by
        simp_rw [show ∀ k, Polyannulus.restrict (K := F₁) (unitBox_zero_le_symmBox hq0 hq1 g N hN) ((F_laurent k).toPolyannulus _) = F₀ k from
          fun _ ↦ Polyannulus.ext fun _ ↦ rfl]
        exact hF₀_coords (Localization.Away (F₀ j)) (algebraMap _ _))
  let u_symm (N : ℕ) (hN : 1 ≤ N) :
      Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g (symmBox q hq0 hq1 g N))) ⟶ A_F₁ :=
    Over.homMk (hglue N hN).choose (hglue N hN).choose_spec.1.1
  have hu_symm_coords (N : ℕ) (hN : 1 ≤ N) (B : Type) [CommRing B] (ψ : Polyannulus F₁ g (symmBox q hq0 hq1 g N) →+* B) :
      L_F₁.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ (u_symm N hN).left) (fun j ↦ ψ ((F_laurent j).toPolyannulus _)) :=
    (hglue N hN).choose_spec.1.2.1 B ψ
  have hu_symm_eval (N : ℕ) (hN : 1 ≤ N) (x : Fin g → F₁ˣ)
      (hx : ∀ i, (symmBox q hq0 hq1 g N).ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ (symmBox q hq0 hq1 g N).R i) :
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) _ x hx).toRingHom) ≫ (u_symm N hN).left = (W.u_F₁ x).left := by
    have h1 : L_F₁.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) _ x hx).toRingHom) ≫ (u_symm N hN).left)
        (fun j ↦ EntireLaurent.eval x (F_laurent j)) := by
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hev_toPoly] using
        hu_symm_coords N hN F₁ (Polyannulus.eval (L := F₁) _ x hx).toRingHom
    have hbase : (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) _ x hx).toRingHom) ≫ (u_symm N hN).left) ≫ A_F₁.hom =
        (W.u_F₁ x).left ≫ A_F₁.hom := by
      have hco : CommRingCat.ofHom (algebraMap F₁ (Polyannulus F₁ g (symmBox q hq0 hq1 g N))) ≫
          CommRingCat.ofHom (Polyannulus.eval (L := F₁) (symmBox q hq0 hq1 g N) x hx).toRingHom = 𝟙 (CommRingCat.of F₁) :=
        CommRingCat.hom_ext (RingHom.ext fun c ↦ (Polyannulus.eval _ x hx).commutes c)
      rw [Category.assoc, (u_symm N hN).w, (W.u_F₁ x).w]; dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← AlgHom.toRingHom_eq_coe, hco, Spec.map_id]
    exact hL_F₁.eq_of_isHomogeneousCoords hbase h1 (hF_coords x) (L_F₁.exists_landsIn _)
  have hu_symm_double (N : ℕ) (hN : 1 ≤ N) :
      specOver (K := F₁) (symmSqAlgHom hq0 hq1 N) ≫ u_symm (2 * N) (by omega) = u_symm N hN ≫ (𝟙 _ * 𝟙 _) := by
    refine Over.OverMorphism.ext (eq_of_eval_unitSeq_eq W.ϖ_F₁ W.hϖ0 W.hϖ1 ?_ A_F₁ _ _ ?_ ?_ fun n ↦ ?_)
    · intro i; simp only [PolyannulusRadii.unit, symmBox, boxRadii, zpow_neg, zpow_natCast]
      exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
    · exact (specOver (K := F₁) (symmSqAlgHom hq0 hq1 N) ≫ u_symm (2 * N) (by omega)).w
    · exact (u_symm N hN ≫ (𝟙 A_F₁ * 𝟙 A_F₁)).w
    · intro x hx
      have hx2 : ∀ i, (symmBox q hq0 hq1 g (2 * N)).ρ i ≤ ‖((x i ^ 2 : F₁ˣ) : F₁)‖ ∧
          ‖((x i ^ 2 : F₁ˣ) : F₁)‖ ≤ (symmBox q hq0 hq1 g (2 * N)).R i := fun i ↦ by
        simp only [Units.val_pow_eq_pow_val, norm_pow, symmBox, boxRadii, x, norm_unitSeq W.ϖ_F₁ W.hϖ0 W.hϖ1 (n i), one_pow, zpow_neg, zpow_natCast]
        exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
      have hLHS : Spec.map (CommRingCat.ofHom (Polyannulus.eval _ x hx).toRingHom) ≫
          (specOver (K := F₁) (symmSqAlgHom hq0 hq1 N) ≫ u_symm (2 * N) (by omega)).left = (W.u_F₁ (fun i ↦ x i ^ 2)).left := by
        simp only [Over.comp_left, specOver, Over.homMk_left, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [show (Polyannulus.eval (L := F₁) _ x hx).toRingHom.comp (symmSqAlgHom hq0 hq1 N).toRingHom =
            (Polyannulus.eval (L := F₁) _ (fun i ↦ x i ^ 2) hx2).toRingHom from
          RingHom.ext fun f ↦ eval_symmSqAlgHom hq0 hq1 N x hx hx2 f]
        exact hu_symm_eval (2 * N) (by omega) (fun i ↦ x i ^ 2) hx2
      have hRHS : Spec.map (CommRingCat.ofHom (Polyannulus.eval _ x hx).toRingHom) ≫ (u_symm N hN ≫ (𝟙 A_F₁ * 𝟙 A_F₁)).left =
          (W.u_F₁ (fun i ↦ x i ^ 2)).left := by
        let ev : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g (symmBox q hq0 hq1 g N))) :=
          Over.homMk (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) _ x hx).toRingHom)) (by
            have hco : CommRingCat.ofHom (algebraMap F₁ (Polyannulus F₁ g (symmBox q hq0 hq1 g N))) ≫
                CommRingCat.ofHom (Polyannulus.eval (L := F₁) (symmBox q hq0 hq1 g N) x hx).toRingHom = 𝟙 (CommRingCat.of F₁) :=
              CommRingCat.hom_ext (RingHom.ext fun c ↦ (Polyannulus.eval _ x hx).commutes c)
            simp only [Over.mk_hom, Spec.algebraMap, ← Spec.map_comp]; rw [hco, Spec.map_id])
        have hev_u : ev ≫ u_symm N hN = W.u_F₁ x := Over.OverMorphism.ext (hu_symm_eval N hN x hx)
        have hmul_eq : ev ≫ (u_symm N hN ≫ (𝟙 A_F₁ * 𝟙 A_F₁)) = W.u_F₁ (fun i ↦ x i ^ 2) := by
          have h2 : ev ≫ (u_symm N hN ≫ (𝟙 A_F₁ * 𝟙 A_F₁)) = (ev ≫ u_symm N hN) * (ev ≫ u_symm N hN) := by
            change (ev ≫ u_symm N hN) ≫ (CartesianMonoidalCategory.lift (𝟙 A_F₁) (𝟙 A_F₁) ≫ μ[A_F₁]) = _
            rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]; rfl
          rw [h2, hev_u, ← map_mul]; congr 1; funext i; simp [pow_two]
        exact congrArg CommaMorphism.left hmul_eq
      exact hLHS.trans hRHS.symm
  exact ⟨F₁, inferInstance, inferInstance, inferInstance, inferInstance, hNA, hFin, inferInstance, ⟨{
    toUniformizationCoreWitness := W, F_laurent := F_laurent, a := a, ha_ample := ha_ample, ha_inj := ha_inj
    hF_mem := hF_mem, hF_span := hF_span, hF_coords := hF_coords, hF_cross := hF_cross
    u_symm := u_symm, hu_symm_coords := hu_symm_coords, hu_symm_eval := hu_symm_eval, hu_symm_double := hu_symm_double }⟩⟩

end PointsWitness

end Lib.AlgebraicGeometry.Degeneration
