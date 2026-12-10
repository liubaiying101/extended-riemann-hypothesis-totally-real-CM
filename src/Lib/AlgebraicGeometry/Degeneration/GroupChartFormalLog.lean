module

public import Lib.AlgebraicGeometry.Degeneration.FormalGroupChart
public import Lib.AlgebraicGeometry.Degeneration.SmoothGroupCharts
import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
import Lib.AlgebraicGeometry.Degeneration.FormalGroupLog
import Lib.AlgebraicGeometry.Degeneration.SubmersiveHensel
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units

/-!
# Scheme-Level Analytic Group Logarithm and Exponential on Smooth Group Charts

Connects `GroupChartAtOne`, `StandardSmoothChart`, the polydisc multiplication bridge, and
`CommFormalGroupLaw` analytic log/exp to construct `AnalyticGroupLogData`,
`nonempty_analyticGroupLogData`, and `exists_analytic_groupLaw_log_exp_of_groupChart`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPowerSeries TauCeti.MvPowerSeries
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

private instance instFactConst {σ : Type*} {ε : ℝ} [h : Fact (0 < ε)] (i : σ) : Fact (0 < (fun _ : σ ↦ ε) i) := h
private abbrev Tate (σ : Type*) {K : Type*} [NormedCommRing K] [IsUltrametricDist K] (r : ℝ) := IsRestricted.subring (R := K) (fun _ : σ ↦ r)
private def resX {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K] (r : ℝ) (i : σ) : Tate σ (K := K) r := ⟨X i, isRestricted_X _ _⟩
private lemma norm_resX {σ K : Type*} [Fintype σ] [NormedCommRing K] [NormOneClass K] [IsUltrametricDist K]
    {r : ℝ} [Fact (0 < r)] (i : σ) : ‖resX (K := K) r i‖ = r := MvPowerSeries.norm_X i

private lemma pointOfAlgHom_comp {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))} [GrpObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init)
    {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂] [Algebra K B₁] [Algebra K B₂] (φ : B₁ →ₐ[K] B₂) (p : letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K] B₁) :
    letI := A.hom.sectionsAlgebra G.W₀; G.pointOfAlgHom (φ.comp p) = Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K B₁)) = Spec.map (CommRingCat.ofHom (algebraMap K B₂))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; exact φ.commutes x) ≫ G.pointOfAlgHom p := by
  let := A.hom.sectionsAlgebra G.W₀; ext1
  change Spec.map (CommRingCat.ofHom (φ.toRingHom.comp p.toRingHom)) ≫ G.W₀_affine.fromSpec = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom p.toRingHom) ≫ G.W₀_affine.fromSpec
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- `G.pointOfAlgHom` is injective because `G.W₀_affine.fromSpec` is an open immersion. -/
theorem GroupChartAtOne.pointOfAlgHom_injective {g : ℕ} {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))} [GrpObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) {B : Type} [CommRing B] [Algebra K B] :
    letI := A.hom.sectionsAlgebra G.W₀; Function.Injective (G.pointOfAlgHom (B := B)) := by
  let := A.hom.sectionsAlgebra G.W₀; intro p q h; have hring := Spec.map_injective ((cancel_mono G.W₀_affine.fromSpec).mp (congrArg Over.Hom.left h)); ext s; exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hring) s

private lemma mul_div_bound {r R M B x : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B) (hx0 : 0 ≤ x) (hx : x ≤ M) (hr : r ≤ R * B / (M + 1)) : (r / R) * x ≤ B :=
  calc (r / R) * x ≤ ((R * B / (M + 1)) / R) * M := by gcongr
    _ = B * (M / (M + 1)) := by field_simp [hR.ne']
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hB
    _ = B := mul_one B

private lemma restrictedEval₂_congr {k : ℕ} {K B : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    (φ : K →+* B) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) {c₁ c₂ : Fin k → ℝ} {a b : Fin k → B} (hab : a = b) (ha : ∀ i, ‖a i‖ ≤ c₁ i) (hb : ∀ i, ‖b i‖ ≤ c₂ i)
    (f : IsRestricted.subring (R := K) c₁) (g : IsRestricted.subring (R := K) c₂) (hfg : (f : MvPowerSeries (Fin k) K) = g) :
    restrictedEval₂ φ a hφ ha f = restrictedEval₂ φ b hφ hb g := by subst hab; simp only [restrictedEval₂_apply, TauCeti.Huber.weightedEval_def, hfg]

private lemma restrictedEval₂_zero_apply {k : ℕ} {K B : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    (φ : K →+* B) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (f : Tate (Fin k) (K := K) r₀) :
    restrictedEval₂ φ (0 : Fin k → B) hφ (fun _ ↦ by simpa using hr₀) f = φ (constantCoeff (f : MvPowerSeries (Fin k) K)) := by
  have h0 : ∀ t : Fin k →₀ ℕ, t ≠ 0 → TauCeti.Huber.weightedEvalTerm φ (0 : Fin k → B) f t = 0 := fun t ht ↦ by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ht; rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]
  have heq : TauCeti.Huber.weightedEvalTerm φ (0 : Fin k → B) f 0 = φ (constantCoeff (f : MvPowerSeries (Fin k) K)) := by rw [TauCeti.Huber.weightedEvalTerm_def]; simp [coeff_zero_eq_constantCoeff_apply]
  exact (hasSum_restrictedEval₂ φ (0 : Fin k → B) hφ (fun _ ↦ by simpa using hr₀) f).unique (heq ▸ hasSum_single 0 fun t ht ↦ h0 t ht)

private def evalZeroAlgHom {k : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {r : ℝ} (hr : 0 < r) : Tate (Fin k) (K := K) r →ₐ[K] K :=
  { restrictedEval₂ (RingHom.id K) (0 : Fin k → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using hr.le) with commutes' := fun a ↦ by simp }

private lemma algHom_comp_restrictedEval₂ {k : ℕ} {K B₁ B₂ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂] (φ : B₁ →ₐ[K] B₂) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) {r₀ : ℝ} [Fact (0 < r₀)] (t : Fin k → B₁) (ht : ∀ j, ‖t j‖ ≤ r₀) (f : Tate (Fin k) (K := K) r₀) :
    φ (restrictedEval₂ (algebraMap K B₁) t (fun a ↦ (norm_algebraMap_isom a).le) ht f) = restrictedEval₂ (algebraMap K B₂) (fun j ↦ φ (t j)) (fun a ↦ (norm_algebraMap_isom a).le) (fun j ↦ (hφ _).trans (ht j)) f :=
  DFunLike.congr_fun (eq_restrictedEval₂ (algebraMap K B₂) (fun j ↦ φ (t j)) (fun a ↦ (norm_algebraMap_isom a).le) (fun j ↦ (hφ _).trans (ht j))
    (φ.toRingHom.comp (restrictedEval₂ (algebraMap K B₁) t (fun a ↦ (norm_algebraMap_isom a).le) ht)) ((AddMonoidHomClass.continuous_of_bound φ 1 (fun b ↦ by simpa using hφ b)).comp (continuous_restrictedEval₂ _ _ _ _)) (fun a ↦ by simp [φ.commutes]) (fun i ↦ by simp)) f

private def rescaleAlgHom {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K] {r r₀ : ℝ} (hr : 0 ≤ r) (hrr₀ : r ≤ r₀) : Tate σ (K := K) r₀ →ₐ[K] Tate σ (K := K) r where
  toFun f := ⟨(f : MvPowerSeries σ K), isRestricted_of_le hr hrr₀ f.property⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl; map_zero' := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl; commutes' _ := Subtype.ext rfl

private lemma norm_rescaleAlgHom_le {σ K : Type*} [Fintype σ] [NormedCommRing K] [IsUltrametricDist K] {r r₀ : ℝ} [Fact (0 < r)] [Fact (0 < r₀)] (hrr₀ : r ≤ r₀) (f : Tate σ (K := K) r₀) :
    ‖rescaleAlgHom (Fact.out : 0 < r).le hrr₀ f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr fun t ↦ (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Fact.out : 0 < r).le _) fun _ _ ↦ pow_le_pow_left₀ (Fact.out : 0 < r).le hrr₀ _) (norm_nonneg _)).trans (norm_coeff_mul_prod_le f t)

private def pairSubst {K τ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r₁ s : ℝ} [Fact (0 < r₁)] [Fact (0 < s)]
    (u v : Fin g → Tate τ (K := K) s) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₁) : Tate (Fin (g + g)) (K := K) r₁ →ₐ[K] Tate τ (K := K) s :=
  restrictedAnalyticSubst (fun k ↦ Sum.elim u v (finSumFinEquiv.symm k)) fun k ↦ by rcases finSumFinEquiv.symm k with j | j <;> simp [hu, hv]

private lemma pairSubst_inl {K τ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r₁ s : ℝ} [Fact (0 < r₁)] [Fact (0 < s)] (u v : Fin g → Tate τ (K := K) s) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₁) (j : Fin g) :
    pairSubst u v hu hv (resX r₁ (Fin.castAdd g j)) = u j := by dsimp only [pairSubst, resX]; rw [show Fin.castAdd g j = finSumFinEquiv (Sum.inl j) from rfl, restrictedAnalyticSubst_X, finSumFinEquiv.symm_apply_apply]; rfl

private lemma pairSubst_inr {K τ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r₁ s : ℝ} [Fact (0 < r₁)] [Fact (0 < s)] (u v : Fin g → Tate τ (K := K) s) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₁) (j : Fin g) :
    pairSubst u v hu hv (resX r₁ (Fin.natAdd g j)) = v j := by dsimp only [pairSubst, resX]; rw [show Fin.natAdd g j = finSumFinEquiv (Sum.inr j) from rfl, restrictedAnalyticSubst_X, finSumFinEquiv.symm_apply_apply]; rfl

private lemma subst_formalGroupSeries_eq {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m) (e : S →ₐ[K] K) {r₁ : ℝ} [Fact (0 < r₁)] (μ_poly : S →ₐ[K] Tate (Fin (g + g)) (K := K) r₁)
    {τ : Type} {s : ℝ} [Fact (0 < s)] (u v : Fin g → Tate τ (K := K) s) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₁) (hu0 : ∀ j, constantCoeff (u j : MvPowerSeries τ K) = 0) (hv0 : ∀ j, constantCoeff (v j : MvPowerSeries τ K) = 0) (i : Fin g) :
    (formalGroupSeriesOfMul C e μ_poly i).subst (Sum.elim (fun j ↦ (u j : MvPowerSeries τ K)) (fun j ↦ (v j : MvPowerSeries τ K))) = ((pairSubst u v hu hv (μ_poly (C.evalHom (.X (.inl i))) - algebraMap K _ (e (C.evalHom (.X (.inl i))))) : Tate τ (K := K) s) : MvPowerSeries τ K) := by
  let gp : Fin (g + g) → Tate τ (K := K) s := fun k ↦ Sum.elim u v (finSumFinEquiv.symm k)
  have hsub : HasSubst (fun k ↦ (gp k : MvPowerSeries τ K)) := hasSubst_of_constantCoeff_zero fun k ↦ by rcases h : finSumFinEquiv.symm k with j | j <;> simp [gp, h, hu0, hv0]
  rw [pairSubst, coe_restrictedAnalyticSubst_eq_subst _ _ hsub]
  have hren : ((μ_poly (C.evalHom (.X (.inl i))) - algebraMap K _ (e (C.evalHom (.X (.inl i)))) : Tate (Fin (g + g)) (K := K) r₁) : MvPowerSeries (Fin (g + g)) K) = MvPowerSeries.rename finSumFinEquiv (formalGroupSeriesOfMul C e μ_poly i) := by
    rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring]; exact ((MvPowerSeries.renameEquiv K finSumFinEquiv).apply_symm_apply _).symm
  rw [hren, MvPowerSeries.subst_rename _ _ hsub]; refine congrArg (MvPowerSeries.subst · _) (funext fun x ↦ ?_)
  rcases x with j | j <;> exact (by change _ = (gp (finSumFinEquiv _) : MvPowerSeries τ K); simp only [gp, finSumFinEquiv.symm_apply_apply]; rfl)

private structure PolydiscChart {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] (g : ℕ) (e : S →ₐ[K] K) where
  m : ℕ
  C : StandardSmoothChart K S g m
  r₀ : ℝ
  δ_rad : ℝ
  hr₀ : 0 < r₀
  hδ_rad : 0 < δ_rad
  chartPt : ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : Fin g → B), (∀ j, ‖t j‖ ≤ r₀) → (S →ₐ[K] B)
  hx : ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : Fin g → B) (ht : ∀ j, ‖t j‖ ≤ r₀) (j : Fin g), chartPt t ht (C.evalHom (.X (.inl j))) = algebraMap K B (e (C.evalHom (.X (.inl j)))) + t j
  hz : ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : Fin g → B) (ht : ∀ j, ‖t j‖ ≤ r₀) (k : Fin m), ‖chartPt t ht (C.evalHom (.X (.inr k))) - algebraMap K B (e (C.evalHom (.X (.inr k))))‖ ≤ δ_rad
  uniq : ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : Fin g → B) (ht : ∀ j, ‖t j‖ ≤ r₀) (φ' : S →ₐ[K] B), (∀ j, φ' (C.evalHom (.X (.inl j))) = algebraMap K B (e (C.evalHom (.X (.inl j)))) + t j) → (∀ k, ‖φ' (C.evalHom (.X (.inr k))) - algebraMap K B (e (C.evalHom (.X (.inr k))))‖ ≤ δ_rad) → φ' = chartPt t ht

private lemma PolydiscChart.comp {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] {g : ℕ} {e : S →ₐ[K] K}
    (P : PolydiscChart g e) {B₁ B₂ : Type} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂] (ψ : B₁ →ₐ[K] B₂) (hψ : ∀ b, ‖ψ b‖ ≤ ‖b‖)
    (t₁ : Fin g → B₁) (ht₁ : ∀ j, ‖t₁ j‖ ≤ P.r₀) {t₂ : Fin g → B₂} (ht₂ : ∀ j, ‖t₂ j‖ ≤ P.r₀) (h : ∀ j, ψ (t₁ j) = t₂ j) : ψ.comp (P.chartPt t₁ ht₁) = P.chartPt t₂ ht₂ :=
  P.uniq _ _ _ (fun j ↦ by simp [P.hx t₁ ht₁ j, ψ.commutes, h j]) fun k ↦ by
    rw [AlgHom.comp_apply, show ψ (P.chartPt t₁ ht₁ (P.C.evalHom (.X (.inr k)))) - algebraMap K _ (e (P.C.evalHom (.X (.inr k)))) =
        ψ (P.chartPt t₁ ht₁ (P.C.evalHom (.X (.inr k))) - algebraMap K _ (e (P.C.evalHom (.X (.inr k))))) by rw [map_sub, ψ.commutes]]
    exact (hψ _).trans (P.hz t₁ ht₁ k)

private lemma PolydiscChart.chartPt_congr {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] {g : ℕ} {e : S →ₐ[K] K}
    (P : PolydiscChart g e) {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
    {t₁ t₂ : Fin g → B} (h : t₁ = t₂) (ht₁ : ∀ j, ‖t₁ j‖ ≤ P.r₀) (ht₂ : ∀ j, ‖t₂ j‖ ≤ P.r₀) : P.chartPt t₁ ht₁ = P.chartPt t₂ ht₂ := by subst h; rfl

private lemma PolydiscChart.zero {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] {g : ℕ} {e : S →ₐ[K] K}
    (P : PolydiscChart g e) {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] :
    P.chartPt (0 : Fin g → B) (fun _ ↦ by simp [P.hr₀.le]) = (Algebra.ofId K B).comp e :=
  (P.uniq 0 _ ((Algebra.ofId K B).comp e) (fun j ↦ by simp) (fun k ↦ by simp [P.hδ_rad.le])).symm

private lemma PolydiscChart.evalZero_comp {K S : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] {g k : ℕ} {e : S →ₐ[K] K}
    (P : PolydiscChart g e) {r : ℝ} [Fact (0 < r)] (v : Fin g → Tate (Fin k) (K := K) r) (hv : ∀ j, ‖v j‖ ≤ P.r₀) (hv0 : ∀ j, constantCoeff (v j : MvPowerSeries (Fin k) K) = 0) :
    (evalZeroAlgHom (k := k) (K := K) Fact.out).comp (P.chartPt v hv) = e := by
  have hr : 0 < r := Fact.out; rw [P.comp (evalZeroAlgHom hr) (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b) v hv (t₂ := 0) (fun _ ↦ by simp [P.hr₀.le])
    (fun j ↦ by change restrictedEval₂ _ _ _ _ (v j) = 0; rw [restrictedEval₂_zero_apply _ _ hr.le, hv0, RingHom.id_apply]), P.zero]; ext s; simp

private theorem exists_polydisc_mul_of_groupChart {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) :
    letI := A.hom.sectionsAlgebra G.W₀; ∃ (P : PolydiscChart g G.eps) (r₁ : ℝ) (_ : 0 < r₁) (_ : r₁ ≤ P.r₀), ∀ [Fact (0 < r₁)],
      ∃ (μ_poly : Γ(A.left, G.W₀) →ₐ[K] Tate (Fin (g + g)) (K := K) r₁) (F : CommFormalGroupLaw K g),
        (∀ i, F.toFun i = formalGroupSeriesOfMul P.C G.eps μ_poly i) ∧ (∀ i, IsRestricted (fun _ ↦ r₁) (F.toFun i)) ∧ (∀ s, constantCoeff (μ_poly s : MvPowerSeries (Fin (g + g)) K) = G.eps s) ∧
        (∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (ψ : Tate (Fin (g + g)) (K := K) r₁ →ₐ[K] B) (hψ : ∀ b, ‖ψ b‖ ≤ ‖b‖),
          G.pointOfAlgHom (ψ.comp μ_poly) = G.pointOfAlgHom (P.chartPt (fun j ↦ ψ (resX r₁ (Fin.castAdd g j))) (fun j ↦ (hψ _).trans (by rw [norm_resX]; exact ‹r₁ ≤ P.r₀›))) *
            G.pointOfAlgHom (P.chartPt (fun j ↦ ψ (resX r₁ (Fin.natAdd g j))) (fun j ↦ (hψ _).trans (by rw [norm_resX]; exact ‹r₁ ≤ P.r₀›)))) := by
  let := A.hom.sectionsAlgebra G.W₀; have := G.isStandardSmooth
  obtain ⟨m, ⟨C⟩⟩ := exists_standardSmoothChart_of_isStandardSmoothOfRelativeDimension (K := K) (S := Γ(A.left, G.W₀)) (g := g)
  obtain ⟨r₀, δ_rad, hr₀, hδ_rad, _, _, hParam⟩ := exists_polydisc_param C G.eps; have hr₀_fact : Fact (0 < r₀) := ⟨hr₀⟩
  let P : PolydiscChart g G.eps := ⟨m, C, r₀, δ_rad, hr₀, hδ_rad, fun t ht ↦ (hParam t ht).choose, fun t ht ↦ (hParam t ht).choose_spec.1, fun t ht ↦ (hParam t ht).choose_spec.2.2.1, fun t ht ↦ (hParam t ht).choose_spec.2.2.2⟩
  let ΦLR₀ : Γ(A.left, G.W₀) ⊗[K] Γ(A.left, G.W₀) →ₐ[K] Tate (Fin (g + g)) (K := K) r₀ :=
    Algebra.TensorProduct.lift (P.chartPt (fun j ↦ resX r₀ (Fin.castAdd g j)) (fun j ↦ (norm_resX (K := K) _).le)) (P.chartPt (fun j ↦ resX r₀ (Fin.natAdd g j)) (fun j ↦ (norm_resX (K := K) _).le)) (fun _ _ ↦ Commute.all _ _)
  let e_pair := Algebra.TensorProduct.lift G.eps G.eps (fun _ _ ↦ Commute.all _ _)
  have hcc_eq : ∀ u, constantCoeff (ΦLR₀ u : MvPowerSeries (Fin (g + g)) K) = e_pair u := fun u ↦ by
    have hcomp : (evalZeroAlgHom (k := g + g) hr₀).comp ΦLR₀ = e_pair := by
      apply Algebra.TensorProduct.ext'; intro s₁ s₂; simp only [AlgHom.comp_apply, ΦLR₀, e_pair, Algebra.TensorProduct.lift_tmul, map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun (P.evalZero_comp _ _ (fun _ ↦ constantCoeff_X _)) s₁) (DFunLike.congr_fun (P.evalZero_comp _ _ (fun _ ↦ constantCoeff_X _)) s₂)
    rw [← RingHom.id_apply (constantCoeff _), ← restrictedEval₂_zero_apply (RingHom.id K) (fun _ ↦ le_rfl) hr₀.le (ΦLR₀ u)]; exact DFunLike.congr_fun hcomp u
  let diff₀ : Tate (Fin (g + g)) (K := K) r₀ := ΦLR₀ G.F - algebraMap K _ (e_pair G.F)
  have hdiff_cc : constantCoeff (diff₀ : MvPowerSeries (Fin (g + g)) K) = 0 := by dsimp only [diff₀]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, map_sub, hcc_eq G.F, constantCoeff_C, sub_self]
  have ha₀_pos : 0 < ‖e_pair G.F‖ := norm_pos_iff.mpr G.eps_F_ne_zero
  let r₁ : ℝ := min r₀ (r₀ * (‖e_pair G.F‖ / 2) / (‖diff₀‖ + 1)); have hr₁ : 0 < r₁ := by positivity
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _; refine ⟨P, r₁, hr₁, hr₁_le, fun {hr₁_fact} ↦ ?_⟩
  let res₀₁ : Tate (Fin (g + g)) (K := K) r₀ →ₐ[K] Tate (Fin (g + g)) (K := K) r₁ := rescaleAlgHom hr₁.le hr₁_le
  let ΦL₁ : Γ(A.left, G.W₀) →ₐ[K] Tate (Fin (g + g)) (K := K) r₁ := P.chartPt (fun j ↦ resX r₁ (Fin.castAdd g j)) (fun j ↦ (norm_resX (K := K) _).trans_le hr₁_le)
  let ΦR₁ : Γ(A.left, G.W₀) →ₐ[K] Tate (Fin (g + g)) (K := K) r₁ := P.chartPt (fun j ↦ resX r₁ (Fin.natAdd g j)) (fun j ↦ (norm_resX (K := K) _).trans_le hr₁_le)
  have hLR₁ : Algebra.TensorProduct.lift ΦL₁ ΦR₁ (fun _ _ ↦ Commute.all _ _) = res₀₁.comp ΦLR₀ := by
    have hL := P.comp res₀₁ (norm_rescaleAlgHom_le hr₁_le) (fun j ↦ resX r₀ (Fin.castAdd g j)) (fun j ↦ (norm_resX (K := K) _).le) (fun j ↦ (norm_resX (K := K) _).trans_le hr₁_le) fun _ ↦ Subtype.ext rfl
    have hR := P.comp res₀₁ (norm_rescaleAlgHom_le hr₁_le) (fun j ↦ resX r₀ (Fin.natAdd g j)) (fun j ↦ (norm_resX (K := K) _).le) (fun j ↦ (norm_resX (K := K) _).trans_le hr₁_le) fun _ ↦ Subtype.ext rfl
    apply Algebra.TensorProduct.ext'; intro s₁ s₂; simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul]; rw [show ΦL₁ = _ from hL.symm, show ΦR₁ = _ from hR.symm]; exact (map_mul res₀₁ _ _).symm
  have hdiff_lt : ‖(Algebra.TensorProduct.lift ΦL₁ ΦR₁ (fun _ _ ↦ Commute.all _ _)) G.F - ⟨MvPowerSeries.C (e_pair G.F), isRestricted_C _ _⟩‖ < ‖e_pair G.F‖ := by
    rw [show (Algebra.TensorProduct.lift ΦL₁ ΦR₁ (fun _ _ ↦ Commute.all _ _)) G.F - ⟨MvPowerSeries.C (e_pair G.F), isRestricted_C _ _⟩ = res₀₁ diff₀ from
      Subtype.ext (by rw [hLR₁]; dsimp only [res₀₁, rescaleAlgHom, diff₀]; simp [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring])]
    exact ((norm_rescaled_le_of_constantCoeff_zero hr₁_le diff₀ hdiff_cc).trans (mul_div_bound hr₀ (norm_nonneg _) (by positivity) (norm_nonneg _) le_rfl (min_le_right _ _))).trans_lt (half_lt_self ha₀_pos)
  have hu : IsUnit ((Algebra.TensorProduct.lift ΦL₁ ΦR₁ (fun _ _ ↦ Commute.all _ _)) G.F) := isUnit_of_norm_sub_C_lt hdiff_lt
  let μ_poly : Γ(A.left, G.W₀) →ₐ[K] Tate (Fin (g + g)) (K := K) r₁ := (IsLocalization.Away.liftAlgHom G.F hu).comp G.comul
  have hμ_comp : ∀ {B : Type} [CommRing B] [Algebra K B] (ψ : Tate (Fin (g + g)) (K := K) r₁ →ₐ[K] B), G.pointOfAlgHom (ψ.comp μ_poly) = G.pointOfAlgHom (ψ.comp ΦL₁) * G.pointOfAlgHom (ψ.comp ΦR₁) :=
    fun ψ ↦ by rw [pointOfAlgHom_comp, G.pointOfAlgHom_comul ΦL₁ ΦR₁ hu, MonObj.comp_mul, ← pointOfAlgHom_comp, ← pointOfAlgHom_comp]
  have h_cc_μ : ∀ s, constantCoeff (μ_poly s : MvPowerSeries (Fin (g + g)) K) = G.eps s := fun s ↦ by
    have heq : (evalZeroAlgHom (k := g + g) hr₁).comp μ_poly = G.eps := G.pointOfAlgHom_injective (by
      rw [hμ_comp _, P.evalZero_comp _ _ (fun _ ↦ constantCoeff_X _), P.evalZero_comp _ _ (fun _ ↦ constantCoeff_X _), show G.pointOfAlgHom G.eps = (1 : Over.mk (Spec.algebraMap K K) ⟶ A) by simpa using G.pointOfAlgHom_comp_eps (B := K), mul_one])
    rw [← RingHom.id_apply (constantCoeff _), ← restrictedEval₂_zero_apply (RingHom.id K) (fun _ ↦ le_rfl) hr₁.le (μ_poly s)]; exact DFunLike.congr_fun heq s
  let F_ser := formalGroupSeriesOfMul C G.eps μ_poly
  have h_cc_F : ∀ i : Fin g, constantCoeff (F_ser i) = 0 := fun i ↦ by simp [F_ser, formalGroupSeriesOfMul, constantCoeff_rename, h_cc_μ]
  have hμ_sub : ∀ {τ : Type} [Fintype τ] {s : ℝ} [Fact (0 < s)] (u v : Fin g → Tate τ (K := K) s) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₁),
      G.pointOfAlgHom ((pairSubst u v hu hv).comp μ_poly) = G.pointOfAlgHom (P.chartPt u (fun j ↦ (hu j).trans hr₁_le)) * G.pointOfAlgHom (P.chartPt v (fun j ↦ (hv j).trans hr₁_le)) :=
    fun u v hu hv ↦ by rw [hμ_comp, P.comp _ (norm_restrictedAnalyticSubst_le _ _) _ _ _ (pairSubst_inl u v hu hv), P.comp _ (norm_restrictedAnalyticSubst_le _ _) _ _ _ (pairSubst_inr u v hu hv)]
  let v_id : Fin g → Tate (Fin g) (K := K) r₁ := fun j ↦ resX r₁ j; have hv_id : ∀ j, ‖v_id j‖ ≤ r₁ := fun j ↦ (norm_resX (K := K) j).le
  have h_zero_lr (u v : Fin g → Tate (Fin g) (K := K) r₁) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₁) (hu0 : ∀ j, constantCoeff (u j : MvPowerSeries (Fin g) K) = 0)
      (hv0 : ∀ j, constantCoeff (v j : MvPowerSeries (Fin g) K) = 0) (hpt : G.pointOfAlgHom (P.chartPt u (fun j ↦ (hu j).trans hr₁_le)) * G.pointOfAlgHom (P.chartPt v (fun j ↦ (hv j).trans hr₁_le)) = G.pointOfAlgHom (P.chartPt v_id (fun j ↦ (hv_id j).trans hr₁_le))) (i : Fin g) :
      (F_ser i).subst (Sum.elim (fun j ↦ (u j : MvPowerSeries (Fin g) K)) (fun j ↦ (v j : MvPowerSeries (Fin g) K))) = MvPowerSeries.X i := by
    have heq : (pairSubst u v hu hv).comp μ_poly = P.chartPt v_id (fun j ↦ (hv_id j).trans hr₁_le) := G.pointOfAlgHom_injective (by rw [hμ_sub u v hu hv, hpt])
    rw [subst_formalGroupSeries_eq C G.eps μ_poly u v hu hv hu0 hv0 i]
    exact congrArg Subtype.val (by rw [map_sub, (pairSubst u v hu hv).commutes, ← AlgHom.comp_apply, heq, P.hx v_id, add_sub_cancel_left] : pairSubst u v hu hv (μ_poly (C.evalHom (.X (.inl i))) - algebraMap K _ (G.eps (C.evalHom (.X (.inl i))))) = v_id i)
  have h_zero_left : ∀ i, (F_ser i).subst (Sum.elim 0 (fun j ↦ MvPowerSeries.X j)) = MvPowerSeries.X i :=
    h_zero_lr 0 v_id (fun _ ↦ by simp [hr₁.le]) hv_id (fun _ ↦ rfl) (fun _ ↦ constantCoeff_X _) (by rw [show P.chartPt (0 : Fin g → Tate (Fin g) (K := K) r₁) _ = (Algebra.ofId K _).comp G.eps from P.zero, G.pointOfAlgHom_comp_eps, one_mul])
  have h_zero_right : ∀ i, (F_ser i).subst (Sum.elim (fun j ↦ MvPowerSeries.X j) 0) = MvPowerSeries.X i :=
    h_zero_lr v_id 0 hv_id (fun _ ↦ by simp [hr₁.le]) (fun _ ↦ constantCoeff_X _) (fun _ ↦ rfl) (by rw [show P.chartPt (0 : Fin g → Tate (Fin g) (K := K) r₁) _ = (Algebra.ofId K _).comp G.eps from P.zero, G.pointOfAlgHom_comp_eps, mul_one])
  let xL_c : Fin g → Tate (Fin g ⊕ Fin g) (K := K) r₁ := fun j ↦ resX r₁ (Sum.inl j); let xR_c : Fin g → Tate (Fin g ⊕ Fin g) (K := K) r₁ := fun j ↦ resX r₁ (Sum.inr j)
  have hxL_c : ∀ j, ‖xL_c j‖ ≤ r₁ := fun j ↦ (norm_resX (K := K) _).le; have hxR_c : ∀ j, ‖xR_c j‖ ≤ r₁ := fun j ↦ (norm_resX (K := K) _).le
  have h_comm : ∀ i, (F_ser i).subst (Sum.elim (fun j ↦ MvPowerSeries.X (Sum.inr j)) (fun j ↦ MvPowerSeries.X (Sum.inl j))) = F_ser i := fun i ↦ by
    have heq : (pairSubst xR_c xL_c hxR_c hxL_c).comp μ_poly = (pairSubst xL_c xR_c hxL_c hxR_c).comp μ_poly :=
      G.pointOfAlgHom_injective (by rw [hμ_sub xR_c xL_c hxR_c hxL_c, hμ_sub xL_c xR_c hxL_c hxR_c, mul_comm])
    have h4 : (F_ser i).subst (Sum.elim (fun j ↦ (xL_c j : MvPowerSeries (Fin g ⊕ Fin g) K)) (fun j ↦ (xR_c j : MvPowerSeries (Fin g ⊕ Fin g) K))) = F_ser i := by
      rw [show Sum.elim (fun j ↦ (xL_c j : MvPowerSeries (Fin g ⊕ Fin g) K)) (fun j ↦ (xR_c j : MvPowerSeries (Fin g ⊕ Fin g) K)) = MvPowerSeries.X from funext fun x ↦ by rcases x with j | j <;> rfl, MvPowerSeries.subst_self]; rfl
    exact (subst_formalGroupSeries_eq C G.eps μ_poly xR_c xL_c hxR_c hxL_c (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _) i).trans
      ((congrArg Subtype.val (by rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, show pairSubst xR_c xL_c hxR_c hxL_c (μ_poly (C.evalHom (.X (.inl i)))) = pairSubst xL_c xR_c hxL_c hxR_c (μ_poly (C.evalHom (.X (.inl i)))) from DFunLike.congr_fun heq _] :
        pairSubst xR_c xL_c hxR_c hxL_c (μ_poly (C.evalHom (.X (.inl i))) - algebraMap K _ (G.eps (C.evalHom (.X (.inl i))))) =
          pairSubst xL_c xR_c hxL_c hxR_c (μ_poly (C.evalHom (.X (.inl i))) - algebraMap K _ (G.eps (C.evalHom (.X (.inl i))))))).trans ((subst_formalGroupSeries_eq C G.eps μ_poly xL_c xR_c hxL_c hxR_c (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _) i).symm.trans h4))
  let df (s : Γ(A.left, G.W₀)) : Tate (Fin (g + g)) (K := K) r₁ := μ_poly s - algebraMap K _ (G.eps s)
  let M_F : ℝ := ∑ j : Fin g, ‖df (C.evalHom (.X (.inl j)))‖; let M_z : ℝ := ∑ k : Fin m, ‖df (C.evalHom (.X (.inr k)))‖
  have hMF_nn : 0 ≤ M_F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r₂ : ℝ := min r₁ (min (r₁ ^ 2 / (M_F + 1)) (r₁ * (δ_rad / 2) / (M_z + 1))); have hr₂ : 0 < r₂ := by positivity
  have hr₂_le : r₂ ≤ r₁ := min_le_left _ _; have hr₂_fact : Fact (0 < r₂) := ⟨hr₂⟩
  let res₁₂ : Tate (Fin (g + g)) (K := K) r₁ →ₐ[K] Tate (Fin (g + g)) (K := K) r₂ := rescaleAlgHom hr₂.le hr₂_le
  have hres₁₂_cont : Continuous res₁₂ := AddMonoidHomClass.continuous_of_bound res₁₂ 1 fun f ↦ by simpa using norm_rescaleAlgHom_le hr₂_le f
  let σ₃ := Fin g ⊕ (Fin g ⊕ Fin g); let t1 : Fin g → Tate σ₃ (K := K) r₂ := fun j ↦ resX r₂ (Sum.inl j); let t2 : Fin g → Tate σ₃ (K := K) r₂ := fun j ↦ resX r₂ (Sum.inr (Sum.inl j)); let t3 : Fin g → Tate σ₃ (K := K) r₂ := fun j ↦ resX r₂ (Sum.inr (Sum.inr j))
  have ht1 : ∀ j, ‖t1 j‖ ≤ r₁ := fun j ↦ (norm_resX (K := K) _).trans_le hr₂_le; have ht2 : ∀ j, ‖t2 j‖ ≤ r₁ := fun j ↦ (norm_resX (K := K) _).trans_le hr₂_le; have ht3 : ∀ j, ‖t3 j‖ ≤ r₁ := fun j ↦ (norm_resX (K := K) _).trans_le hr₂_le
  have pair_prop (u v : Fin g → Tate σ₃ (K := K) r₂) (hu : ∀ j, ‖u j‖ ≤ r₂) (hv : ∀ j, ‖v j‖ ≤ r₂) (hu0 : ∀ j, constantCoeff (u j : MvPowerSeries σ₃ K) = 0) (hv0 : ∀ j, constantCoeff (v j : MvPowerSeries σ₃ K) = 0) :
      ∃ hx : ∀ j, ‖pairSubst u v (fun j ↦ (hu j).trans hr₂_le) (fun j ↦ (hv j).trans hr₂_le) (df (C.evalHom (.X (.inl j))))‖ ≤ r₁,
      (∀ j, constantCoeff (pairSubst u v (fun j ↦ (hu j).trans hr₂_le) (fun j ↦ (hv j).trans hr₂_le) (df (C.evalHom (.X (.inl j)))) : MvPowerSeries σ₃ K) = 0) ∧
      (pairSubst u v (fun j ↦ (hu j).trans hr₂_le) (fun j ↦ (hv j).trans hr₂_le)).comp μ_poly = P.chartPt (fun j ↦ pairSubst u v _ _ (df (C.evalHom (.X (.inl j))))) (fun j ↦ (hx j).trans hr₁_le) := by
    let ψ := pairSubst u v (fun j ↦ (hu j).trans hr₂_le) (fun j ↦ (hv j).trans hr₂_le)
    have hfac : (restrictedAnalyticSubst (fun k ↦ Sum.elim u v (finSumFinEquiv.symm k)) fun k ↦ by rcases finSumFinEquiv.symm k with l | l <;> simp [hu, hv]).comp res₁₂ = ψ :=
      eq_restrictedAnalyticSubst _ _ _ ((continuous_restrictedAnalyticSubst _ _).comp hres₁₂_cont) fun k ↦ by change restrictedAnalyticSubst _ _ ⟨X k, isRestricted_monomial _ (Finsupp.single k 1) 1⟩ = _; rw [restrictedAnalyticSubst_X]
    have hcc (s : Γ(A.left, G.W₀)) : constantCoeff (df s : MvPowerSeries (Fin (g + g)) K) = 0 := by dsimp only [df]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, map_sub, h_cc_μ, constantCoeff_C, sub_self]
    have hbd (s : Γ(A.left, G.W₀)) : ‖ψ (df s)‖ ≤ (r₂ / r₁) * ‖df s‖ := by rw [← hfac]; exact (norm_restrictedAnalyticSubst_le _ _ _).trans (norm_rescaled_le_of_constantCoeff_zero hr₂_le _ (hcc _))
    refine ⟨fun j ↦ (hbd _).trans <| mul_div_bound hr₁ hMF_nn hr₁.le (norm_nonneg _)
        (Finset.single_le_sum (f := fun l ↦ ‖df (C.evalHom (.X (.inl l)))‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
        (by rw [← sq]; exact (min_le_right r₁ (min (r₁ ^ 2 / (M_F + 1)) (r₁ * (δ_rad / 2) / (M_z + 1)))).trans (min_le_left _ _)),
      fun j ↦ by
        let gp : Fin (g + g) → Tate σ₃ (K := K) r₂ := fun k ↦ Sum.elim u v (finSumFinEquiv.symm k)
        have hsub : HasSubst (fun k ↦ (gp k : MvPowerSeries σ₃ K)) := hasSubst_of_constantCoeff_zero fun k ↦ by rcases h : finSumFinEquiv.symm k with l | l <;> simp [gp, h, hu0, hv0]
        dsimp only [ψ, pairSubst]; rw [coe_restrictedAnalyticSubst_eq_subst _ _ hsub, constantCoeff_subst_of_constantCoeff_zero hsub (fun k ↦ by rcases h : finSumFinEquiv.symm k with l | l <;> simp [gp, h, hu0, hv0])]; simp [hcc _],
      P.uniq _ _ _ (fun j ↦ by dsimp only [df]; rw [AlgHom.comp_apply, map_sub, ψ.commutes]; ring) fun k ↦ by
        rw [AlgHom.comp_apply, show ψ (μ_poly (C.evalHom (.X (.inr k)))) - algebraMap K _ (G.eps (C.evalHom (.X (.inr k)))) = ψ (df (C.evalHom (.X (.inr k)))) by dsimp only [df]; rw [map_sub, ψ.commutes]]
        exact (hbd _).trans <| (mul_div_bound hr₁ hMz_nn (by positivity) (norm_nonneg _) (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) ((min_le_right _ _).trans (min_le_right _ _))).trans (half_le_self hδ_rad.le)⟩
  obtain ⟨hu₁₂, hu₁₂_0, h12_eq⟩ := pair_prop t1 t2 (fun j ↦ (norm_resX (K := K) _).le) (fun j ↦ (norm_resX (K := K) _).le) (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _)
  obtain ⟨hu₂₃, hu₂₃_0, h23_eq⟩ := pair_prop t2 t3 (fun j ↦ (norm_resX (K := K) _).le) (fun j ↦ (norm_resX (K := K) _).le) (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _)
  let u₁₂ : Fin g → Tate σ₃ (K := K) r₂ := fun j ↦ pairSubst t1 t2 ht1 ht2 (df (C.evalHom (.X (.inl j))))
  let u₂₃ : Fin g → Tate σ₃ (K := K) r₂ := fun j ↦ pairSubst t2 t3 ht2 ht3 (df (C.evalHom (.X (.inl j))))
  have heq_assoc : (pairSubst u₁₂ t3 hu₁₂ ht3).comp μ_poly = (pairSubst t1 u₂₃ ht1 hu₂₃).comp μ_poly :=
    G.pointOfAlgHom_injective (by rw [hμ_sub u₁₂ t3 hu₁₂ ht3, hμ_sub t1 u₂₃ ht1 hu₂₃, ← h12_eq, ← h23_eq, hμ_sub t1 t2 ht1 ht2, hμ_sub t2 t3 ht2 ht3, mul_assoc])
  have h_assoc : ∀ i, (F_ser i).subst (Sum.elim (fun j ↦ (F_ser j).subst (Sum.elim (fun k ↦ (MvPowerSeries.X (Sum.inl k) : MvPowerSeries σ₃ K)) (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k))))) (fun j ↦ MvPowerSeries.X (Sum.inr (Sum.inr j)))) =
      (F_ser i).subst (Sum.elim (fun j ↦ (MvPowerSeries.X (Sum.inl j) : MvPowerSeries σ₃ K)) (fun j ↦ (F_ser j).subst (Sum.elim (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k))) (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inr k)))))) := fun i ↦ by
    have hL1 : (fun j ↦ (F_ser j).subst (Sum.elim (fun k ↦ (MvPowerSeries.X (Sum.inl k) : MvPowerSeries σ₃ K)) (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k))))) = fun j ↦ (u₁₂ j : MvPowerSeries σ₃ K) :=
      funext fun j ↦ subst_formalGroupSeries_eq C G.eps μ_poly t1 t2 ht1 ht2 (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _) j
    have hR1 : (fun j ↦ (F_ser j).subst (Sum.elim (fun k ↦ (MvPowerSeries.X (Sum.inr (Sum.inl k)) : MvPowerSeries σ₃ K)) (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inr k))))) = fun j ↦ (u₂₃ j : MvPowerSeries σ₃ K) :=
      funext fun j ↦ subst_formalGroupSeries_eq C G.eps μ_poly t2 t3 ht2 ht3 (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _) j
    rw [hL1, hR1]
    exact (subst_formalGroupSeries_eq C G.eps μ_poly u₁₂ t3 hu₁₂ ht3 hu₁₂_0 (fun _ ↦ constantCoeff_X _) i).trans
      ((congrArg Subtype.val (by dsimp only [df]; rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, show pairSubst u₁₂ t3 hu₁₂ ht3 (μ_poly (C.evalHom (.X (.inl i)))) = pairSubst t1 u₂₃ ht1 hu₂₃ (μ_poly (C.evalHom (.X (.inl i)))) from DFunLike.congr_fun heq_assoc _] :
        pairSubst u₁₂ t3 hu₁₂ ht3 (df (C.evalHom (.X (.inl i)))) = pairSubst t1 u₂₃ ht1 hu₂₃ (df (C.evalHom (.X (.inl i)))))).trans
        (subst_formalGroupSeries_eq C G.eps μ_poly t1 u₂₃ ht1 hu₂₃ (fun _ ↦ constantCoeff_X _) hu₂₃_0 i).symm)
  obtain ⟨F, hFeq, hFres⟩ := exists_commFormalGroupLaw_of_polydiscMul C G.eps hr₁ μ_poly h_cc_F h_zero_left h_zero_right h_comm h_assoc
  refine ⟨μ_poly, F, hFeq, hFres, h_cc_μ, fun ψ hψ ↦ ?_⟩; rw [hμ_comp ψ, P.comp ψ hψ _ _ _ (fun _ ↦ rfl), P.comp ψ hψ _ _ _ (fun _ ↦ rfl)]

/-- Analytic logarithm and exponential data on a smooth commutative group scheme chart `G`. -/
structure AnalyticGroupLogData (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] (g : ℕ) (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) where
  m : ℕ
  C : letI := A.hom.sectionsAlgebra G.W₀; StandardSmoothChart K Γ(A.left, G.W₀) g m
  ε : ℝ
  δ_rad : ℝ
  hε : 0 < ε
  hδ_rad : 0 < δ_rad
  expAlg : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B], {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε} → (Γ(A.left, G.W₀) →ₐ[K] B)
  expAlg_zero : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B], expAlg ⟨0, fun _ ↦ by simpa using hε.le⟩ = (Algebra.ofId K B).comp G.eps
  expAlg_injective : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B], Function.Injective (expAlg (B := B))
  expPt_mul : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (x y : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}),
    G.pointOfAlgHom (expAlg x) * G.pointOfAlgHom (expAlg y) = G.pointOfAlgHom (expAlg ⟨x.1 + y.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩)
  logOfAlg : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (p : Γ(A.left, G.W₀) →ₐ[K] B),
    (∀ j, ‖p (C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (C.evalHom (.X (.inl j))))‖ ≤ ε) →
    (∀ k, ‖p (C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (C.evalHom (.X (.inr k))))‖ ≤ δ_rad) → {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}
  expAlg_logOfAlg : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (p : Γ(A.left, G.W₀) →ₐ[K] B)
    (hp₁ : ∀ j, ‖p (C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (C.evalHom (.X (.inl j))))‖ ≤ ε)
    (hp₂ : ∀ k, ‖p (C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (C.evalHom (.X (.inr k))))‖ ≤ δ_rad), expAlg (logOfAlg p hp₁ hp₂) = p
  expAlg_comp : letI := A.hom.sectionsAlgebra G.W₀; ∀ {B₁ B₂ : Type} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂] (φ : B₁ →ₐ[K] B₂) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (x : {t : Fin g → B₁ // ∀ j, ‖t j‖ ≤ ε}),
    φ.comp (expAlg x) = expAlg ⟨fun i ↦ φ (x.1 i), fun i ↦ (hφ _).trans (x.2 i)⟩

namespace AnalyticGroupLogData
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init} (D : AnalyticGroupLogData K g A G)

/-- The `B`-point `Over.mk (Spec.algebraMap K B) ⟶ A` associated to `t ∈ D(B, D.ε)`. -/
def expPt {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ D.ε}) : Over.mk (Spec.algebraMap K B) ⟶ A := G.pointOfAlgHom (D.expAlg t)

theorem expPt_zero {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] :
    D.expPt ⟨0, fun _ ↦ by simpa using D.hε.le⟩ = (1 : Over.mk (Spec.algebraMap K B) ⟶ A) := by let := A.hom.sectionsAlgebra G.W₀; rw [expPt, D.expAlg_zero, G.pointOfAlgHom_comp_eps]
theorem expPt_injective {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] :
    Function.Injective (D.expPt (B := B)) := by let := A.hom.sectionsAlgebra G.W₀; exact G.pointOfAlgHom_injective.comp D.expAlg_injective
theorem expPt_inv {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (x : {t : Fin g → B // ∀ j, ‖t j‖ ≤ D.ε}) :
    (D.expPt x)⁻¹ = D.expPt ⟨-x.1, fun i ↦ by simpa using x.2 i⟩ := by
  have h2 : (⟨x.1 + -x.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (by simpa using x.2 i))⟩ : {t : Fin g → B // ∀ j, ‖t j‖ ≤ D.ε}) = ⟨0, fun _ ↦ by simpa using D.hε.le⟩ := Subtype.ext (add_neg_cancel x.1)
  exact inv_eq_of_mul_eq_one_right <| (D.expPt_mul x ⟨-x.1, fun i ↦ by simpa using x.2 i⟩).trans <| (congrArg D.expPt h2).trans D.expPt_zero
theorem expPt_comp {B₁ B₂ : Type} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁] [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂]
    (φ : B₁ →ₐ[K] B₂) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (x : {t : Fin g → B₁ // ∀ j, ‖t j‖ ≤ D.ε}) : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (D.expPt x).left = (D.expPt ⟨fun i ↦ φ (x.1 i), fun i ↦ (hφ _).trans (x.2 i)⟩).left := by
  let := A.hom.sectionsAlgebra G.W₀; have h := congrArg Over.Hom.left (pointOfAlgHom_comp G φ (D.expAlg x)); rw [D.expAlg_comp φ hφ x] at h; exact h.symm
end AnalyticGroupLogData

/-- Existence of `AnalyticGroupLogData` on any `GroupChartAtOne`. -/
theorem nonempty_analyticGroupLogData {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) : Nonempty (AnalyticGroupLogData K g A G) := by
  let := A.hom.sectionsAlgebra G.W₀
  obtain ⟨P, r₁, hr₁, hr₁_le, hPol⟩ := exists_polydisc_mul_of_groupChart G; have hr₁_fact : Fact (0 < r₁) := ⟨hr₁⟩
  obtain ⟨μ_poly, F, hFeq, hFres, h_cc_μ, hμ_pt⟩ := hPol
  obtain ⟨ε₀, hε₀, hlog, hexp, hFε, hLogExp⟩ := F.exists_isRestricted_formalLog_and_formalExp ⟨r₁, hr₁, hFres⟩
  have hε₀_fact : Fact (0 < ε₀) := ⟨hε₀⟩; obtain ⟨hlog_norm, hexp_norm, hF_norm, hMain⟩ := hLogExp
  let Mz : ℝ := ∑ k : Fin P.m, ‖μ_poly (P.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (P.C.evalHom (.X (.inr k))))‖
  have hMz_nn : 0 ≤ Mz := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r₂ : ℝ := min r₁ (r₁ * (P.δ_rad / 2) / (Mz + 1)); have hr₂ : 0 < r₂ := by have := P.hδ_rad; positivity
  let ε : ℝ := min ε₀ (min P.r₀ r₂); have hε : 0 < ε := by have := P.hr₀; positivity
  have hε_ε₀ : ε ≤ ε₀ := min_le_left _ _; have hε_r₀ : ε ≤ P.r₀ := (min_le_right _ _).trans (min_le_left _ _); have hε_r₂ : ε ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _); have hε_r₁ : ε ≤ r₁ := hε_r₂.trans (min_le_left _ _); have hε_fact : Fact (0 < ε) := ⟨hε⟩
  have hresc : ∀ {σ : Type} [Fintype σ] (f : MvPowerSeries σ K) (hf : IsRestricted (fun _ ↦ ε₀) f), constantCoeff f = 0 →
      ‖(⟨f, hf⟩ : Tate σ (K := K) ε₀)‖ ≤ ε₀ → ‖(⟨f, isRestricted_of_le hε.le hε_ε₀ hf⟩ : Tate σ (K := K) ε)‖ ≤ ε := fun f hf hcc hn ↦
    (norm_rescaled_le_of_constantCoeff_zero hε_ε₀ ⟨f, hf⟩ hcc).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (div_mul_cancel₀ _ hε₀.ne'))
  let logChart {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}) : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε} :=
    ⟨fun i ↦ restrictedEval₂ (algebraMap K B) t.1 (fun a ↦ (norm_algebraMap_isom a).le) t.2 ⟨F.formalLog i, isRestricted_of_le hε.le hε_ε₀ (hlog i)⟩, fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (hresc _ _ (F.formalLog_constantCoeff i) (hlog_norm i))⟩
  let expChart {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}) : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε} :=
    ⟨fun i ↦ restrictedEval₂ (algebraMap K B) t.1 (fun a ↦ (norm_algebraMap_isom a).le) t.2 ⟨F.formalExp i, isRestricted_of_le hε.le hε_ε₀ (hexp i)⟩, fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (hresc _ _ (F.formalExp_constantCoeff i) (hexp_norm i))⟩
  let expAlg {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}) : Γ(A.left, G.W₀) →ₐ[K] B := P.chartPt (expChart t).1 (fun j ↦ ((expChart t).2 j).trans hε_r₀)
  have hLE_D : ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}), logChart (expChart t) = t := fun {B} _ _ _ _ _ t ↦ by
    obtain ⟨-, -, hLE, -, -, -⟩ := hMain (A := B)
    have hx : (expChart t).1 = fun j ↦ restrictedEval₂ (algebraMap K B) t.1 (fun a ↦ (norm_algebraMap_isom a).le) (fun l ↦ (t.2 l).trans hε_ε₀) ⟨F.formalExp j, hexp j⟩ := funext fun j ↦ restrictedEval₂_congr _ _ rfl _ _ _ _ rfl
    have h0 := congrArg Subtype.val (hLE ⟨t.1, fun j ↦ (t.2 j).trans hε_ε₀⟩); dsimp only at h0
    refine Subtype.ext <| Eq.trans (funext fun i ↦ ?_) h0; exact restrictedEval₂_congr _ _ hx _ _ _ _ rfl
  have hEL_D : ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}), expChart (logChart t) = t := fun {B} _ _ _ _ _ t ↦ by
    obtain ⟨-, -, -, hEL, -, -⟩ := hMain (A := B)
    have hl : (logChart t).1 = fun j ↦ restrictedEval₂ (algebraMap K B) t.1 (fun a ↦ (norm_algebraMap_isom a).le) (fun l ↦ (t.2 l).trans hε_ε₀) ⟨F.formalLog j, hlog j⟩ := funext fun j ↦ restrictedEval₂_congr _ _ rfl _ _ _ _ rfl
    have h0 := congrArg Subtype.val (hEL ⟨t.1, fun j ↦ (t.2 j).trans hε_ε₀⟩); dsimp only at h0
    refine Subtype.ext <| Eq.trans (funext fun i ↦ ?_) h0; exact restrictedEval₂_congr _ _ hl _ _ _ _ rfl
  refine ⟨{
    m := P.m, C := P.C, ε := ε, δ_rad := P.δ_rad, hε := hε, hδ_rad := P.hδ_rad, expAlg := expAlg,
    expAlg_zero := fun {B} _ _ _ _ _ ↦ by
      have hexp0 : (expChart (⟨0, fun _ ↦ by simpa using hε.le⟩ : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε})).1 = 0 := by ext i; dsimp only [expChart]; rw [restrictedEval₂_zero_apply _ _ hε.le, F.formalExp_constantCoeff i, map_zero, Pi.zero_apply]
      dsimp only [expAlg]; rw [P.chartPt_congr hexp0 _ (fun _ ↦ by simp [P.hr₀.le]), P.zero],
    expAlg_injective := fun {B} _ _ _ _ _ x y hxy ↦ by
      have hexp_eq : expChart x = expChart y := Subtype.ext <| funext fun j ↦ by have h1 := congrArg (fun f : Γ(A.left, G.W₀) →ₐ[K] B ↦ f (P.C.evalHom (.X (.inl j)))) hxy; dsimp only [expAlg] at h1; simpa [P.hx] using h1
      exact (hLE_D x).symm.trans ((congrArg logChart hexp_eq).trans (hLE_D y)),
    expPt_mul := fun {B} _ _ _ _ _ x y ↦ by
      let φ := algebraMap K B; have hφ : ∀ r, ‖φ r‖ ≤ ‖r‖ := fun r ↦ (norm_algebraMap_isom r).le; let D := {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}; let pairArg : D → D → Fin (g + g) → B := fun u v k ↦ Sum.elim u.1 v.1 (finSumFinEquiv.symm k)
      have hpair_r₁ (u v : D) (k : Fin (g + g)) : ‖pairArg u v k‖ ≤ r₁ := by rcases h : finSumFinEquiv.symm k with j | j <;> simp [pairArg, h, (u.2 _).trans hε_r₁, (v.2 _).trans hε_r₁]
      let evAlg (u v : D) : Tate (Fin (g + g)) (K := K) r₁ →ₐ[K] B := { restrictedEval₂ φ (pairArg u v) hφ (hpair_r₁ u v) with commutes' := fun a ↦ by simp [φ] }
      let groupAdd (u v : D) : D := ⟨fun i ↦ restrictedEval₂ φ (pairArg u v) hφ (fun k ↦ by rcases h : finSumFinEquiv.symm k with j | j <;> simp [pairArg, h, u.2, v.2]) (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) ⟨F.toFun i, isRestricted_of_le hε.le hε_ε₀ (hFε i)⟩),
        fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans ((IsRestricted.norm_renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) _).trans_le (hresc _ _ (F.constantCoeff_toFun i) (hF_norm i)))⟩
      have halg_x (u v : D) (j : Fin g) : (evAlg u v).comp μ_poly (P.C.evalHom (.X (.inl j))) = φ (G.eps (P.C.evalHom (.X (.inl j)))) + (groupAdd u v).1 j := by
        have hF_j : ((μ_poly (P.C.evalHom (.X (.inl j))) - algebraMap K _ (G.eps (P.C.evalHom (.X (.inl j)))) : Tate (Fin (g + g)) (K := K) r₁) : MvPowerSeries (Fin (g + g)) K) =
            (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) ⟨F.toFun j, isRestricted_of_le hε.le hε_ε₀ (hFε j)⟩ : MvPowerSeries (Fin (g + g)) K) := by
          rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, IsRestricted.coe_renameAlgEquiv]; dsimp only; rw [hFeq j]; exact ((renameEquiv K finSumFinEquiv).apply_symm_apply _).symm
        have heval : (evAlg u v).comp μ_poly (P.C.evalHom (.X (.inl j))) - φ (G.eps (P.C.evalHom (.X (.inl j)))) = (groupAdd u v).1 j := by
          rw [AlgHom.comp_apply, show (evAlg u v) (μ_poly _) - φ _ = (evAlg u v) (μ_poly _ - algebraMap K _ (G.eps _)) by rw [map_sub, (evAlg u v).commutes]]; exact restrictedEval₂_congr φ hφ rfl _ _ _ _ hF_j
        exact (sub_eq_iff_eq_add.mp heval).trans (add_comm _ _)
      have halg_z (u v : D) (k : Fin P.m) : ‖(evAlg u v).comp μ_poly (P.C.evalHom (.X (.inr k))) - φ (G.eps (P.C.evalHom (.X (.inr k))))‖ ≤ P.δ_rad := by
        let df := μ_poly (P.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (P.C.evalHom (.X (.inr k))))
        have hcc0 : constantCoeff (df : MvPowerSeries (Fin (g + g)) K) = 0 := by dsimp only [df]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, map_sub, h_cc_μ, constantCoeff_C, sub_self]
        rw [show (evAlg u v).comp μ_poly (P.C.evalHom (.X (.inr k))) - φ (G.eps (P.C.evalHom (.X (.inr k)))) =
            restrictedEval₂ φ (pairArg u v) hφ (fun l ↦ by rcases h : finSumFinEquiv.symm l with j | j <;> simp [pairArg, h, u.2, v.2]) (⟨df, isRestricted_of_le hε.le hε_r₁ df.property⟩ : Tate (Fin (g + g)) (K := K) ε) by
          rw [AlgHom.comp_apply, show (evAlg u v) (μ_poly _) - φ _ = (evAlg u v) df by dsimp only [df]; rw [map_sub, (evAlg u v).commutes]]; exact restrictedEval₂_congr φ hφ rfl _ _ _ _ rfl]
        exact (norm_restrictedEval₂_le _ _ _ _ _).trans <| (norm_rescaled_le_of_constantCoeff_zero hε_r₁ df hcc0).trans <|
          (mul_div_bound hr₁ hMz_nn (div_nonneg P.hδ_rad.le zero_le_two) (norm_nonneg _)
            (Finset.single_le_sum (f := fun l ↦ ‖μ_poly (P.C.evalHom (.X (.inr l))) - algebraMap K _ (G.eps (P.C.evalHom (.X (.inr l))))‖) (fun l _ ↦ norm_nonneg _) (Finset.mem_univ k))
            (hε_r₂.trans (min_le_right r₁ (r₁ * (P.δ_rad / 2) / (Mz + 1))))).trans (half_le_self P.hδ_rad.le)
      have hmul_eq := hμ_pt (evAlg (expChart x) (expChart y)) (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b)
      have hL : P.chartPt (fun j ↦ evAlg (expChart x) (expChart y) (resX r₁ (Fin.castAdd g j))) (fun j ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (by rw [norm_resX]; exact hr₁_le)) = expAlg x :=
        P.chartPt_congr (funext fun j ↦ by change restrictedEval₂ φ (pairArg _ _) hφ _ (resX r₁ (Fin.castAdd g j)) = _; rw [resX, restrictedEval₂_X, show Fin.castAdd g j = finSumFinEquiv (Sum.inl j) from rfl]; dsimp only [pairArg]; rw [finSumFinEquiv.symm_apply_apply]; rfl) _ _
      have hR : P.chartPt (fun j ↦ evAlg (expChart x) (expChart y) (resX r₁ (Fin.natAdd g j))) (fun j ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (by rw [norm_resX]; exact hr₁_le)) = expAlg y :=
        P.chartPt_congr (funext fun j ↦ by change restrictedEval₂ φ (pairArg _ _) hφ _ (resX r₁ (Fin.natAdd g j)) = _; rw [resX, restrictedEval₂_X, show Fin.natAdd g j = finSumFinEquiv (Sum.inr j) from rfl]; dsimp only [pairArg]; rw [finSumFinEquiv.symm_apply_apply]; rfl) _ _
      have hcomp_eq := P.uniq (groupAdd (expChart x) (expChart y)).1 (fun j ↦ ((groupAdd (expChart x) (expChart y)).2 j).trans hε_r₀) _ (halg_x (expChart x) (expChart y)) (halg_z (expChart x) (expChart y))
      obtain ⟨-, -, -, -, -, hExpAdd⟩ := hMain (A := B)
      have hexp_eq (z : D) : (expChart z).1 = fun j ↦ restrictedEval₂ φ z.1 hφ (fun l ↦ (z.2 l).trans hε_ε₀) ⟨F.formalExp j, hexp j⟩ := funext fun j ↦ restrictedEval₂_congr _ _ rfl _ _ _ _ rfl
      have harg : pairArg (expChart x) (expChart y) = fun k ↦ Sum.elim (fun j ↦ restrictedEval₂ φ x.1 hφ (fun l ↦ (x.2 l).trans hε_ε₀) ⟨F.formalExp j, hexp j⟩) (fun j ↦ restrictedEval₂ φ y.1 hφ (fun l ↦ (y.2 l).trans hε_ε₀) ⟨F.formalExp j, hexp j⟩) (finSumFinEquiv.symm k) := by
        ext k; rcases h : finSumFinEquiv.symm k with r | r <;> simp [pairArg, h, hexp_eq x, hexp_eq y]
      have hadd_exp : (groupAdd (expChart x) (expChart y)).1 = (expChart ⟨x.1 + y.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩).1 := by
        refine Eq.trans (funext fun i ↦ ?_) ((hExpAdd ⟨x.1, fun j ↦ (x.2 j).trans hε_ε₀⟩ ⟨y.1, fun j ↦ (y.2 j).trans hε_ε₀⟩).trans (hexp_eq ⟨x.1 + y.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩).symm)
        exact restrictedEval₂_congr _ _ harg _ _ _ _ (by rw [IsRestricted.coe_renameAlgEquiv, IsRestricted.coe_renameAlgEquiv])
      rw [← hL, ← hR, ← hmul_eq, hcomp_eq]; exact congrArg G.pointOfAlgHom (P.chartPt_congr hadd_exp _ _),
    logOfAlg := fun {B} _ _ _ _ _ p hp₁ _ ↦ logChart ⟨fun j ↦ p (P.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (P.C.evalHom (.X (.inl j)))), hp₁⟩,
    expAlg_logOfAlg := fun {B} _ _ _ _ _ p hp₁ hp₂ ↦ by
      let t : {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε} := ⟨fun j ↦ p (P.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (P.C.evalHom (.X (.inl j)))), hp₁⟩
      dsimp only [expAlg]; rw [P.chartPt_congr (congrArg Subtype.val (hEL_D t)) _ (fun j ↦ (t.2 j).trans hε_r₀), ← P.uniq _ _ p (fun j ↦ by simp [t]) hp₂],
    expAlg_comp := fun {B₁ B₂} _ _ _ _ _ _ _ _ _ _ φ hφ x ↦ P.comp φ hφ _ _ _ fun i ↦ by dsimp only [expChart]; exact algHom_comp_restrictedEval₂ φ hφ x.1 x.2 _ }⟩

/-- **Scheme-level analytic logarithm and exponential on a smooth commutative group chart**. -/
theorem exists_analytic_groupLaw_log_exp_of_groupChart
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) :
    ∃ (ε : ℝ) (_hε : 0 < ε), ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B],
        let D := {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}
        ∃ (expPt : D → (Over.mk (Spec.algebraMap K B) ⟶ A)),
          expPt ⟨0, fun _ ↦ by simpa using _hε.le⟩ = 1 ∧ Function.Injective expPt ∧
          (∀ x y : D, expPt x * expPt y = expPt ⟨x.1 + y.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩) ∧
          (∀ x : D, (expPt x)⁻¹ = expPt ⟨-x.1, fun i ↦ by simpa using x.2 i⟩) := by
  obtain ⟨D⟩ := nonempty_analyticGroupLogData G; exact ⟨D.ε, D.hε, fun {B} _ _ _ _ _ ↦ ⟨D.expPt, D.expPt_zero, D.expPt_injective, fun x y ↦ D.expPt_mul x y, fun x ↦ D.expPt_inv x⟩⟩

end Lib.AlgebraicGeometry.Degeneration
