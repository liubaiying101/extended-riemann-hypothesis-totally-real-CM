module

public import Lib.AlgebraicGeometry.Degeneration.GroupChartFormalLog
public import Lib.AlgebraicGeometry.Degeneration.PadicTorusExp
public import Lib.General.Geometry.ProjectiveSpace
import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
import Lib.AlgebraicGeometry.Degeneration.ProjectiveCompactGroupExt
import Lib.AlgebraicGeometry.Degeneration.SubmersiveHensel
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst

/-!
# Open Torus Subgroups and Finite Index in Projective Smooth Commutative Group Schemes

1. `AnalyticGroupLogData.logOfAlg_comp`: functoriality of `logOfAlg` under contractive `K`-algebra maps.
2. `AnalyticGroupLogData.exists_logOfAlg_norm_le`: quantitative norm shrinkage for `logOfAlg` near `1`.
3. `finite_quotient_of_analytic_unitTorus_hom`: any injective `unitTorusSubgroup K₁ g →* A(K₁)`
   that is locally analytic near `1` into a `GroupChartAtOne` has finite index in `A(K₁)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPowerSeries TauCeti.MvPowerSeries
open scoped Matrix

namespace Lib.AlgebraicGeometry.Degeneration

private instance instFactConstTorus {σ : Type*} {ε : ℝ} [h : Fact (0 < ε)] (i : σ) : Fact (0 < (fun _ : σ ↦ ε) i) := h
private abbrev TateBall (σ : Type*) {K : Type*} [NormedCommRing K] [IsUltrametricDist K] (r : ℝ) := IsRestricted.subring (R := K) (fun _ : σ ↦ r)

private lemma restrictedEval₂_congr' {k : ℕ} {K B : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    (φ : K →+* B) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) {c₁ c₂ : Fin k → ℝ} {a b : Fin k → B} (hab : a = b) (ha : ∀ i, ‖a i‖ ≤ c₁ i) (hb : ∀ i, ‖b i‖ ≤ c₂ i)
    (f : IsRestricted.subring (R := K) c₁) (g : IsRestricted.subring (R := K) c₂) (hfg : (f : MvPowerSeries (Fin k) K) = g) :
    restrictedEval₂ φ a hφ ha f = restrictedEval₂ φ b hφ hb g := by subst hab; simp only [restrictedEval₂_apply, TauCeti.Huber.weightedEval_def, hfg]
private lemma mul_div_bound' {r R M B x : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B) (hx0 : 0 ≤ x) (hx : x ≤ M) (hr : r ≤ R * B / (M + 1)) : (r / R) * x ≤ B :=
  (calc (r / R) * x ≤ ((R * B / (M + 1)) / R) * M := by gcongr
    _ = B * (M / (M + 1)) := by field_simp [hR.ne']).trans <| (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hB).trans_eq (mul_one B)
private def rescaleAlg' {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K] {r r₀ : ℝ} (hr : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    TateBall σ (K := K) r₀ →ₐ[K] TateBall σ (K := K) r where
  toFun f := ⟨(f : MvPowerSeries σ K), isRestricted_of_le hr hrr₀ f.property⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl; map_zero' := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl; commutes' _ := Subtype.ext rfl
private def evalZeroAlg' {k : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    TateBall (Fin k) (K := K) r₀ →ₐ[K] K :=
  { restrictedEval₂ (RingHom.id K) (0 : Fin k → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using hr₀) with commutes' := fun _ ↦ by simp }
private lemma evalZeroAlg'_apply {k : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (f : TateBall (Fin k) (K := K) r₀) : evalZeroAlg' hr₀ f = constantCoeff (f : MvPowerSeries (Fin k) K) := by
  have h0 : ∀ t : Fin k →₀ ℕ, t ≠ 0 → TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin k → K) f t = 0 := fun t ht ↦ by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ht; rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]
  have heq : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin k → K) f 0 = constantCoeff (f : MvPowerSeries (Fin k) K) := by
    rw [TauCeti.Huber.weightedEvalTerm_def]; simp [coeff_zero_eq_constantCoeff_apply]
  exact (hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin k → K) (fun _ ↦ le_rfl) (fun _ ↦ by simpa using hr₀) f).unique (heq ▸ hasSum_single 0 fun t ht ↦ h0 t ht)
private lemma norm_rescaled_sub_eps_le {K S : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CommRing S] [Algebra K S]
    {g : ℕ} {r s : ℝ} [Fact (0 < r)] [Fact (0 < s)] (hsr : s ≤ r) (ψ : S →ₐ[K] TateBall (Fin g) (K := K) r) (e : S →ₐ[K] K)
    (hcc : ∀ a, constantCoeff (ψ a : MvPowerSeries (Fin g) K) = e a) (a : S) :
    ‖(rescaleAlg' (Fact.out : 0 < s).le hsr).comp ψ a - algebraMap K _ (e a)‖ ≤ (s / r) * ‖ψ a - algebraMap K _ (e a)‖ := by
  let df := ψ a - algebraMap K _ (e a)
  have hcc0 : constantCoeff (df : MvPowerSeries (Fin g) K) = 0 := by
    dsimp only [df]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, map_sub, hcc, constantCoeff_C, sub_self]
  rw [show (rescaleAlg' (Fact.out : 0 < s).le hsr).comp ψ a - algebraMap K _ (e a) = rescaleAlg' (Fact.out : 0 < s).le hsr df from Subtype.ext (by simp [df, rescaleAlg'])]
  exact norm_rescaled_le_of_constantCoeff_zero hsr df hcc0

section LogOfAlgProperties
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init}
/-- Functoriality of `AnalyticGroupLogData.logOfAlg` under contractive `K`-algebra homomorphisms. -/
theorem AnalyticGroupLogData.logOfAlg_comp (D : AnalyticGroupLogData K g A G)
    {B₁ B₂ : Type} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂]
    (φ : B₁ →ₐ[K] B₂) (hφ : ∀ b, ‖φ b‖ ≤ ‖b‖) (p : letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K] B₁)
    (hp₁ : letI := A.hom.sectionsAlgebra G.W₀; ∀ j, ‖p (D.C.evalHom (.X (.inl j))) - algebraMap K B₁ (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ D.ε)
    (hp₂ : letI := A.hom.sectionsAlgebra G.W₀; ∀ k, ‖p (D.C.evalHom (.X (.inr k))) - algebraMap K B₁ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ D.δ_rad)
    (hq₁ : letI := A.hom.sectionsAlgebra G.W₀; ∀ j, ‖(φ.comp p) (D.C.evalHom (.X (.inl j))) - algebraMap K B₂ (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ D.ε :=
      fun j ↦ by let := A.hom.sectionsAlgebra G.W₀; rw [AlgHom.comp_apply, show φ (p _) - algebraMap K B₂ (G.eps _) = φ (p _ - algebraMap K B₁ (G.eps _)) by rw [map_sub, φ.commutes]]; exact (hφ _).trans (hp₁ j))
    (hq₂ : letI := A.hom.sectionsAlgebra G.W₀; ∀ k, ‖(φ.comp p) (D.C.evalHom (.X (.inr k))) - algebraMap K B₂ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ D.δ_rad :=
      fun k ↦ by let := A.hom.sectionsAlgebra G.W₀; rw [AlgHom.comp_apply, show φ (p _) - algebraMap K B₂ (G.eps _) = φ (p _ - algebraMap K B₁ (G.eps _)) by rw [map_sub, φ.commutes]]; exact (hφ _).trans (hp₂ k)) :
    letI := A.hom.sectionsAlgebra G.W₀
    D.logOfAlg (φ.comp p) hq₁ hq₂ = ⟨fun i ↦ φ ((D.logOfAlg p hp₁ hp₂).1 i), fun i ↦ (hφ _).trans ((D.logOfAlg p hp₁ hp₂).2 i)⟩ := by
  let := A.hom.sectionsAlgebra G.W₀; apply D.expAlg_injective; rw [D.expAlg_logOfAlg, ← D.expAlg_comp φ hφ, D.expAlg_logOfAlg]

/-- Quantitative norm shrinkage of `AnalyticGroupLogData.logOfAlg` near `G.eps`. -/
theorem AnalyticGroupLogData.exists_logOfAlg_norm_le (D : AnalyticGroupLogData K g A G) {η : ℝ} (hη : 0 < η) :
    ∃ (r_in δ_in : ℝ) (_ : 0 < r_in) (_ : 0 < δ_in) (hr_in_le : r_in ≤ D.ε) (hδ_in_le : δ_in ≤ D.δ_rad),
      ∀ {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
        (p : letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K] B), letI := A.hom.sectionsAlgebra G.W₀
        ∀ (hp₁ : ∀ j, ‖p (D.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ r_in)
          (hp₂ : ∀ k, ‖p (D.C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ δ_in),
        ∀ i : Fin g, ‖(D.logOfAlg p (fun j ↦ (hp₁ j).trans hr_in_le) (fun k ↦ (hp₂ k).trans hδ_in_le)).1 i‖ ≤ η := by
  let := A.hom.sectionsAlgebra G.W₀
  obtain ⟨r₀, δ_rad_u, hr₀, hδ_rad_u, _, _, hParam⟩ := exists_polydisc_param D.C G.eps; have hr₀_fact : Fact (0 < r₀) := ⟨hr₀⟩
  let t₀ : Fin g → TateBall (Fin g) (K := K) r₀ := fun j ↦ ⟨X j, isRestricted_X _ j⟩
  obtain ⟨p₀, hp₀_x, _, hp₀_z, _⟩ := hParam t₀ (fun j ↦ by simp [t₀, MvPowerSeries.norm_X])
  let ev₀ : TateBall (Fin g) (K := K) r₀ →ₐ[K] K := evalZeroAlg' hr₀.le
  have hev₀_eq : ev₀.comp p₀ = G.eps := by
    obtain ⟨_, -, -, -, huniq_K⟩ := hParam (0 : Fin g → K) (fun _ ↦ by simpa using hr₀.le)
    refine (huniq_K (ev₀.comp p₀) (fun j ↦ by change ev₀ (p₀ _) = _ + 0; rw [hp₀_x j, map_add, AlgHom.commutes]; simp [ev₀, evalZeroAlg', t₀])
      fun k ↦ by
        rw [AlgHom.comp_apply, show ev₀ (p₀ (D.C.evalHom (.X (.inr k)))) - algebraMap K K (G.eps (D.C.evalHom (.X (.inr k)))) =
            ev₀ (p₀ (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))) by rw [map_sub, AlgHom.commutes]]
        exact (norm_restrictedEval₂_le _ _ _ _ _).trans (hp₀_z k)).trans (huniq_K G.eps (fun j ↦ by simp) (fun k ↦ by simp [hδ_rad_u.le])).symm
  have hcc_p₀ : ∀ s, constantCoeff (p₀ s : MvPowerSeries (Fin g) K) = G.eps s := fun s ↦ by
    have h := AlgHom.congr_fun hev₀_eq s; dsimp only [AlgHom.comp_apply] at h; rwa [evalZeroAlg'_apply] at h
  let δ_min : ℝ := min D.δ_rad δ_rad_u; have hδ_min : 0 < δ_min := lt_min D.hδ_rad hδ_rad_u
  let Mz_u : ℝ := ∑ k : Fin D.m, ‖p₀ (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))‖
  have hMz_u : 0 ≤ Mz_u := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r_u : ℝ := min D.ε (min r₀ (r₀ * (δ_min / 2) / (Mz_u + 1))); have hr_u : 0 < r_u := by have := D.hε; positivity
  have hr_u_ε : r_u ≤ D.ε := min_le_left _ _; have hr_u_r₀ : r_u ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _); have hr_u_fact : Fact (0 < r_u) := ⟨hr_u⟩
  let p_u : Γ(A.left, G.W₀) →ₐ[K] TateBall (Fin g) (K := K) r_u := (rescaleAlg' hr_u.le hr_u_r₀).comp p₀
  have hp_u₁ : ∀ j, ‖p_u (D.C.evalHom (.X (.inl j))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ D.ε := fun j ↦ by
    have heq : p_u (D.C.evalHom (.X (.inl j))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j)))) = ⟨X j, isRestricted_X _ j⟩ := Subtype.ext <| by
      change (p₀ (D.C.evalHom (.X (.inl j))) : MvPowerSeries (Fin g) K) - (algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j)))) : MvPowerSeries (Fin g) K) = X j
      rw [hp₀_x j, Subring.coe_add, coe_algebraMap_isRestrictedSubring]; change MvPowerSeries.C _ + X j - MvPowerSeries.C _ = X j; ring
    rw [heq, MvPowerSeries.norm_X]; exact hr_u_ε
  have hp_u_z_min : ∀ k, ‖p_u (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ δ_min := fun k ↦
    (norm_rescaled_sub_eps_le hr_u_r₀ p₀ G.eps hcc_p₀ _).trans <| (mul_div_bound' hr₀ hMz_u (by positivity) (norm_nonneg _)
      (Finset.single_le_sum (f := fun l ↦ ‖p₀ (D.C.evalHom (.X (.inr l))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr l))))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) ((min_le_right _ _).trans (min_le_right _ _))).trans (half_le_self hδ_min.le)
  have hp_u₂ : ∀ k, ‖p_u (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ D.δ_rad := fun k ↦ (hp_u_z_min k).trans (min_le_left _ _)
  let L_u := D.logOfAlg p_u hp_u₁ hp_u₂
  let ev_u0 : TateBall (Fin g) (K := K) r_u →ₐ[K] K := evalZeroAlg' hr_u.le
  have hev_u0_pu : ev_u0.comp p_u = D.expAlg ⟨0, fun _ ↦ by simpa using D.hε.le⟩ := by
    rw [D.expAlg_zero]; ext s; change ev_u0 (p_u s) = G.eps s; dsimp only [ev_u0, p_u, rescaleAlg']; rw [evalZeroAlg'_apply]; exact hcc_p₀ s
  have hL_u_cc : ∀ i, constantCoeff (L_u.1 i : MvPowerSeries (Fin g) K) = 0 := fun i ↦ by
    have h0 : D.logOfAlg (ev_u0.comp p_u) (fun j ↦ by simp [D.hε.le, hev_u0_pu, D.expAlg_zero]) (fun k ↦ by simp [D.hδ_rad.le, hev_u0_pu, D.expAlg_zero]) =
        ⟨0, fun _ ↦ by simpa using D.hε.le⟩ := D.expAlg_injective (by rw [D.expAlg_logOfAlg, hev_u0_pu])
    have hi := congrFun (congrArg Subtype.val ((D.logOfAlg_comp ev_u0 (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b) p_u hp_u₁ hp_u₂).symm.trans h0)) i
    change ev_u0 (L_u.1 i) = 0 at hi; rwa [evalZeroAlg'_apply] at hi
  let r_in : ℝ := min r_u (r_u * min η D.ε / (D.ε + 1)); have hr_in : 0 < r_in := by have := D.hε; positivity
  have hr_in_ru : r_in ≤ r_u := min_le_left _ _; have hr_in_ε : r_in ≤ D.ε := hr_in_ru.trans hr_u_ε
  refine ⟨r_in, δ_min, hr_in, hδ_min, hr_in_ε, min_le_left _ _, fun {B} _ _ _ _ _ p hp₁ hp₂ i ↦ ?_⟩
  let φ := algebraMap K B; have hφ : ∀ r, ‖φ r‖ ≤ ‖r‖ := fun r ↦ (norm_algebraMap_isom r).le
  let t : Fin g → B := fun j ↦ p (D.C.evalHom (.X (.inl j))) - φ (G.eps (D.C.evalHom (.X (.inl j))))
  let ev_t : TateBall (Fin g) (K := K) r_u →ₐ[K] B := { restrictedEval₂ φ t hφ (fun j ↦ (hp₁ j).trans hr_in_ru) with commutes' := fun a ↦ by simp [φ] }
  have hp_eq : ev_t.comp p_u = p := by
    obtain ⟨_, -, -, -, huniq_B⟩ := hParam t (fun j ↦ (hp₁ j).trans (hr_in_ru.trans hr_u_r₀))
    refine (huniq_B (ev_t.comp p_u) (fun j ↦ by
      have heq : p_u (D.C.evalHom (.X (.inl j))) = algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j)))) + ⟨X j, isRestricted_X _ j⟩ :=
        Subtype.ext <| by change (p₀ (D.C.evalHom (.X (.inl j))) : MvPowerSeries (Fin g) K) = _; rw [hp₀_x j]; simp [t₀]
      rw [AlgHom.comp_apply, heq, map_add, ev_t.commutes]; simp [ev_t, φ, t]) (fun k ↦ by
      rw [AlgHom.comp_apply, show ev_t (p_u (D.C.evalHom (.X (.inr k)))) - φ (G.eps (D.C.evalHom (.X (.inr k)))) =
          ev_t (p_u (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))) by rw [map_sub, ev_t.commutes]]
      exact (norm_restrictedEval₂_le _ _ _ _ _).trans ((hp_u_z_min k).trans (min_le_right _ _)))).trans
      (huniq_B p (fun j ↦ by simp [t, φ]) (fun k ↦ (hp₂ k).trans (min_le_right _ _))).symm
  have hlog_eq := congrFun (congrArg Subtype.val (D.logOfAlg_comp ev_t (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b) p_u hp_u₁ hp_u₂)) i
  have hcongr_log : ∀ (q₁ q₂ : Γ(A.left, G.W₀) →ₐ[K] B), q₁ = q₂ → ∀ h1a h2a h1b h2b, D.logOfAlg q₁ h1a h2a = D.logOfAlg q₂ h1b h2b :=
    fun _ _ hq _ _ _ _ ↦ by subst hq; rfl
  have hpi : (D.logOfAlg p (fun j ↦ (hp₁ j).trans hr_in_ε) (fun k ↦ (hp₂ k).trans (min_le_left _ _))).1 i = ev_t (L_u.1 i) :=
    (congrFun (congrArg Subtype.val (hcongr_log p (ev_t.comp p_u) hp_eq.symm _ _ _ _)) i).trans hlog_eq
  have hr_in_fact : Fact (0 < r_in) := ⟨hr_in⟩
  have hev_rin : ev_t (L_u.1 i) = restrictedEval₂ φ t hφ hp₁ (rescaleAlg' hr_in.le hr_in_ru (L_u.1 i)) := restrictedEval₂_congr' φ hφ rfl _ hp₁ _ _ rfl
  rw [hpi, hev_rin]
  exact ((norm_restrictedEval₂_le φ t hφ hp₁ _).trans (norm_rescaled_le_of_constantCoeff_zero hr_in_ru (L_u.1 i) (hL_u_cc i))).trans <|
    (mul_div_bound' hr_u D.hε.le (le_min hη.le D.hε.le) (norm_nonneg _) (L_u.2 i) (min_le_right _ _)).trans (min_le_left _ _)

end LogOfAlgProperties

section AdditiveLinearityGeneral

private lemma restrictedEval₂_arg_congr' {k : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S] [IsUltrametricDist R] [IsUltrametricDist S] [CompleteSpace S]
    {c : Fin k → ℝ} (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) {a b : Fin k → S} (hab : a = b) (ha : ∀ i, ‖a i‖ ≤ c i) (hb : ∀ i, ‖b i‖ ≤ c i) (f : IsRestricted.subring (R := R) c) :
    restrictedEval₂ φ a hφ ha f = restrictedEval₂ φ b hφ hb f := by subst hab; rfl

private theorem additive_isRestricted_eq_mulVec_of_nat_norm_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (p : ℕ) (hp_pos : 0 < p) (hp_norm : ‖(p : K)‖ < 1) {g : ℕ} {r₀ : ℝ} [hr₀ : Fact (0 < r₀)] (L : Fin g → TateBall (Fin g) (K := K) r₀)
    (hadd : ∀ z₁ z₂ : {z : Fin g → K // ∀ i, ‖z i‖ ≤ r₀}, ∀ (h12 : ∀ i, ‖(z₁.1 + z₂.1) i‖ ≤ r₀),
      ∀ i, restrictedEval₂ (RingHom.id K) (z₁.1 + z₂.1) (fun _ ↦ le_rfl) h12 (L i) =
        restrictedEval₂ (RingHom.id K) z₁.1 (fun _ ↦ le_rfl) z₁.2 (L i) + restrictedEval₂ (RingHom.id K) z₂.1 (fun _ ↦ le_rfl) z₂.2 (L i)) :
    let M : Matrix (Fin g) (Fin g) K := fun i j ↦ coeff (Finsupp.single j 1) (L i).1
    ∀ (z : {z : Fin g → K // ∀ i, ‖z i‖ ≤ r₀}) (i : Fin g), restrictedEval₂ (RingHom.id K) z.1 (fun _ ↦ le_rfl) z.2 (L i) = (M *ᵥ z.1) i := by
  intro M z i
  have hnat_smul (n : ℕ) (w : {w : Fin g → K // ∀ j, ‖w j‖ ≤ r₀}) (hn : ∀ j, ‖((n : K) • w.1) j‖ ≤ r₀) :
      restrictedEval₂ (RingHom.id K) ((n : K) • w.1) (fun _ ↦ le_rfl) hn (L i) = (n : K) * restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (L i) := by
    induction n with
    | zero =>
      have h0w : ∀ j, ‖(0 : Fin g → K) j‖ ≤ r₀ := fun _ ↦ by simp [hr₀.out.le]
      have h00 := hadd ⟨0, h0w⟩ ⟨0, h0w⟩ (fun j ↦ by simp [hr₀.out.le]) i; simp only [add_zero] at h00
      have hz : restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) h0w (L i) = 0 := by linear_combination -h00
      simpa only [Nat.cast_zero, zero_smul, zero_mul] using hz
    | succ n ih =>
      have hn' : ∀ j, ‖((n : K) • w.1) j‖ ≤ r₀ := fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K n)).trans (w.2 j)
      have hsum : ((n + 1 : ℕ) : K) • w.1 = (n : K) • w.1 + w.1 := by ext j; simp [add_mul]
      have h12 : ∀ j, ‖((n : K) • w.1 + w.1) j‖ ≤ r₀ := fun j ↦ by rw [← hsum]; exact hn j
      calc restrictedEval₂ (RingHom.id K) ((↑(n + 1) : K) • w.1) (fun _ ↦ le_rfl) hn (L i)
          = restrictedEval₂ (RingHom.id K) ((n : K) • w.1 + w.1) (fun _ ↦ le_rfl) h12 (L i) := restrictedEval₂_arg_congr' _ _ hsum _ _ _
        _ = restrictedEval₂ (RingHom.id K) ((n : K) • w.1) (fun _ ↦ le_rfl) hn' (L i) + restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (L i) := hadd ⟨_, hn'⟩ w h12 i
        _ = (↑(n + 1) : K) * restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (L i) := by rw [ih hn']; push_cast; ring
  let : ∀ j : Fin 1, Fact (0 < (fun _ : Fin 1 ↦ (1 : ℝ)) j) := fun _ ↦ ⟨zero_lt_one⟩
  let R₁ := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)); let X₀ : R₁ := ⟨X 0, isRestricted_X _ 0⟩
  let gz : Fin g → R₁ := fun j ↦ algebraMap K R₁ (z.1 j) * X₀
  have hgz : ∀ j, ‖gz j‖ ≤ r₀ := fun j ↦ (norm_mul_le _ _).trans <|
    ((mul_le_mul (norm_algebraMap_isRestrictedSubring _).le (norm_X 0).le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)).trans (z.2 j)
  let val := restrictedEval₂ (RingHom.id K) z.1 (fun _ ↦ le_rfl) z.2 (L i)
  let H : R₁ := restrictedAnalyticSubst gz hgz (L i) - algebraMap K R₁ val * X₀
  have hH_zero : ∀ m : ℕ, restrictedEval₂ (RingHom.id K) (fun _ ↦ (p ^ m : K)) (fun _ ↦ le_rfl)
      (fun _ ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hp_norm.le) H = 0 := fun m ↦ by
    let ht_le : ∀ _ : Fin 1, ‖(p ^ m : K)‖ ≤ 1 := fun _ ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hp_norm.le
    have hgz_eval : (fun j ↦ restrictedEval₂ (RingHom.id K) (fun _ ↦ (p ^ m : K)) (fun _ ↦ le_rfl) ht_le (gz j)) = ((p ^ m : ℕ) : K) • z.1 :=
      funext fun j ↦ by dsimp only [gz, R₁]; rw [map_mul, restrictedEval₂_algebraMap]; simp only [X₀, restrictedEval₂_X, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Nat.cast_pow]
    have hsmul_le : ∀ j, ‖(((p ^ m : ℕ) : K) • z.1) j‖ ≤ r₀ := fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Nat.cast_pow]; exact (mul_le_of_le_one_left (norm_nonneg _) (ht_le 0)).trans (z.2 j)
    have hsub_eval := restrictedEval₂_restrictedAnalyticSubst (RingHom.id K) (fun _ ↦ le_rfl) (fun _ ↦ (p ^ m : K)) ht_le gz hgz (L i)
    change restrictedEval₂ (RingHom.id K) (fun _ ↦ (p ^ m : K)) (fun _ ↦ le_rfl) ht_le (restrictedAnalyticSubst gz hgz (L i) - algebraMap K R₁ val * X₀) = 0
    dsimp only [R₁] at hsub_eval ⊢
    rw [map_sub, map_mul, restrictedEval₂_algebraMap, restrictedEval₂_X, RingHom.id_apply, hsub_eval,
      restrictedEval₂_arg_congr' _ _ hgz_eval _ hsmul_le, hnat_smul (p ^ m) z hsmul_le, Nat.cast_pow, mul_comm val _, sub_self]
  have hH : H = 0 := eq_zero_of_eval_seq_zero H (fun m ↦ (p ^ m : K)) (fun m ↦ pow_ne_zero m (Nat.cast_ne_zero.mpr hp_pos.ne'))
    (fun m ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hp_norm.le)
    (by simpa [tendsto_zero_iff_norm_tendsto_zero, norm_pow] using Filter.Tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_norm) Filter.tendsto_id) hH_zero
  have hc := congrArg (fun f : R₁ ↦ coeff (Finsupp.single 0 1) (f : MvPowerSeries (Fin 1) K)) (sub_eq_zero.mp hH); rw [coeff_restrictedAnalyticSubst] at hc
  have hR_coeff : coeff (Finsupp.single 0 1) ((algebraMap K R₁ val * X₀ : R₁) : MvPowerSeries (Fin 1) K) = val := by rw [Subring.coe_mul, coe_algebraMap_isRestrictedSubring]; simp [X₀]
  have hterm (α : Fin g →₀ ℕ) : coeff α (L i).1 * coeff (Finsupp.single 0 1) (∏ j, ((gz j : MvPowerSeries (Fin 1) K) ^ α j)) =
      if α.degree = 1 then coeff α (L i).1 * ∏ j, (z.1 j) ^ α j else 0 := by
    have hprod_gz : ∏ j, ((gz j : MvPowerSeries (Fin 1) K) ^ α j) = C (∏ j, (z.1 j) ^ α j) * X 0 ^ α.degree := by
      have hfac (j : Fin g) : (gz j : MvPowerSeries (Fin 1) K) ^ α j = C ((z.1 j) ^ α j) * X 0 ^ α j := by rw [Subring.coe_mul, coe_algebraMap_isRestrictedSubring, mul_pow, ← map_pow]
      simp_rw [hfac, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      rw [show (∑ j : Fin g, α j) = α.degree from (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm]
    rw [hprod_gz, coeff_C_mul, coeff_X_pow]; by_cases hdeg : α.degree = 1 <;> simp [hdeg, Ne.symm]
  simp_rw [hterm] at hc
  let S₁ : Finset (Fin g →₀ ℕ) := Finset.univ.image fun j : Fin g ↦ Finsupp.single j 1
  have hsupp : ∀ α ∉ S₁, (if α.degree = 1 then coeff α (L i).1 * ∏ j, (z.1 j) ^ α j else 0) = 0 := fun α hα ↦ by
    split_ifs with hdeg
    · exfalso; apply hα
      have hsum : ∑ j : Fin g, α j = 1 := (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm.trans hdeg
      obtain ⟨j, _, hj_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
      have hj1 : α j = 1 := le_antisymm ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum) (Nat.pos_of_ne_zero hj_pos)
      have hle := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j); rw [hsum, hj1] at hle
      have hother : ∀ k ≠ j, α k = 0 := fun k hkj ↦ Finset.sum_eq_zero_iff.mp (by omega : ∑ x ∈ Finset.univ.erase j, α x = 0) k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Finsupp.ext fun k ↦ by by_cases h : k = j <;> simp [h, hj1, hother]⟩
    · rfl
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ h ↦ Finsupp.single_left_injective one_ne_zero h), hR_coeff] at hc
  change val = (M *ᵥ z.1) i; rw [← hc, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by simp [M, Finsupp.single_apply]

end AdditiveLinearityGeneral

section MainTheorem
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory

private lemma spec_algebraMap_self {K : Type} [Field K] : Spec.algebraMap K K = 𝟙 (Spec (CommRingCat.of K)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap K K)) = _; rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
private def overIsoPtsEquiv {S : Scheme} {X Y A : Over S} [GrpObj A] (e : X ≅ Y) : (Y ⟶ A) ≃* (X ⟶ A) where
  toFun p := e.hom ≫ p; invFun q := e.inv ≫ q
  left_inv p := by dsimp only; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  right_inv q := by dsimp only; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  map_mul' p q := by
    change e.hom ≫ (CartesianMonoidalCategory.lift p q ≫ μ[A]) = CartesianMonoidalCategory.lift (e.hom ≫ p) (e.hom ≫ q) ≫ μ[A]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
private lemma overIsoPtsEquiv_eqToIso_left {S X : Scheme} {f g : X ⟶ S} (h : f = g) {A : Over S} [GrpObj A]
    (x : Over.mk g ⟶ A) : @Eq (X ⟶ A.left) (overIsoPtsEquiv (eqToIso (congrArg Over.mk h)) x).left x.left := by
  subst h; change (𝟙 _ ≫ x).left = x.left; simp
private def idToAlgPtsEquiv {K : Type} [Field K] (A : Over (Spec (CommRingCat.of K))) [GrpObj A] :
    (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) ≃* (Over.mk (Spec.algebraMap K K) ⟶ A) :=
  overIsoPtsEquiv (eqToIso (congrArg Over.mk (spec_algebraMap_self (K := K))))
private lemma idToAlgPtsEquiv_left {K : Type} [Field K] (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) : @Eq (Spec (CommRingCat.of K) ⟶ A.left) (idToAlgPtsEquiv A x).left x.left :=
  overIsoPtsEquiv_eqToIso_left (spec_algebraMap_self (K := K)) x

private lemma finite_quotient_of_analytic_log_ball {V E K₁ κ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Finite (IsLocalRing.ResidueField V)] [Field E] [Algebra V E] [IsFractionRing V E]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [CharZero K₁] [NormedAlgebra (DVRFrac V E) K₁]
    [Module.Finite (DVRFrac V E) K₁] [Fintype κ] {g : ℕ} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsCommMonObj A]
    (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom) {W_init : A.left.Opens} {G : GroupChartAtOne g A W_init}
    (D : AnalyticGroupLogData K₁ g A G) (u₁ : unitTorusSubgroup K₁ g →* (Over.mk (𝟙 (Spec (CommRingCat.of K₁))) ⟶ A))
    (hu₁_inj : Function.Injective u₁) {r_s : ℝ} (hr_s : 0 < r_s) (hr_s_exp : r_s ≤ torusExpRadius K₁ g) [Fact (0 < r_s)]
    (L_ser : {t : Fin g → TateBall (Fin g) (K := K₁) r_s // ∀ i, ‖t i‖ ≤ D.ε})
    (hL_pt : ∀ (z : Fin g → K₁) (hz : ∀ i, ‖z i‖ ≤ r_s),
      D.expPt ⟨fun i ↦ restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) hz (L_ser.1 i), fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (L_ser.2 i)⟩ =
      idToAlgPtsEquiv A (u₁ ⟨torusExpPt ⟨z, fun i ↦ (hz i).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩)) :
    Finite ((Over.mk (𝟙 (Spec (CommRingCat.of K₁))) ⟶ A) ⧸ u₁.range) := by
  let := A.hom.sectionsAlgebra G.W₀; let ιPts := idToAlgPtsEquiv A
  let evL (z : Fin g → K₁) (hz : ∀ i, ‖z i‖ ≤ r_s) : {t : Fin g → K₁ // ∀ i, ‖t i‖ ≤ D.ε} :=
    ⟨fun i ↦ restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) hz (L_ser.1 i), fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (L_ser.2 i)⟩
  have hadd_L : ∀ z₁ z₂ : {z : Fin g → K₁ // ∀ i, ‖z i‖ ≤ r_s}, ∀ (h12 : ∀ i, ‖(z₁.1 + z₂.1) i‖ ≤ r_s),
      ∀ i, restrictedEval₂ (RingHom.id K₁) (z₁.1 + z₂.1) (fun _ ↦ le_rfl) h12 (L_ser.1 i) =
        restrictedEval₂ (RingHom.id K₁) z₁.1 (fun _ ↦ le_rfl) z₁.2 (L_ser.1 i) + restrictedEval₂ (RingHom.id K₁) z₂.1 (fun _ ↦ le_rfl) z₂.2 (L_ser.1 i) := fun z₁ z₂ h12 i ↦ by
    have hpt : D.expPt (evL (z₁.1 + z₂.1) h12) =
        D.expPt ⟨(evL z₁.1 z₁.2).1 + (evL z₂.1 z₂.2).1, fun k ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((evL z₁.1 z₁.2).2 k) ((evL z₂.1 z₂.2).2 k))⟩ :=
      calc D.expPt (evL (z₁.1 + z₂.1) h12)
          = ιPts (u₁ ⟨torusExpPt ⟨z₁.1 + z₂.1, fun k ↦ (h12 k).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩) := hL_pt (z₁.1 + z₂.1) h12
        _ = ιPts (u₁ ⟨torusExpPt ⟨z₁.1, fun k ↦ (z₁.2 k).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩) *
            ιPts (u₁ ⟨torusExpPt ⟨z₂.1, fun k ↦ (z₂.2 k).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩) := by
          rw [← map_mul ιPts, ← map_mul u₁]
          exact congrArg (fun x ↦ ιPts (u₁ x)) (Subtype.ext (torusExpPt_add ⟨z₁.1, fun k ↦ (z₁.2 k).trans hr_s_exp⟩ ⟨z₂.1, fun k ↦ (z₂.2 k).trans hr_s_exp⟩ (fun k ↦ (h12 k).trans hr_s_exp)))
        _ = D.expPt (evL z₁.1 z₁.2) * D.expPt (evL z₂.1 z₂.2) := by rw [hL_pt z₁.1 z₁.2, hL_pt z₂.1 z₂.2]
        _ = _ := D.expPt_mul (evL z₁.1 z₁.2) (evL z₂.1 z₂.2)
    exact congrFun (congrArg Subtype.val (D.expPt_injective hpt)) i
  obtain ⟨p, hp_pos, hp_norm_dvr⟩ := exists_nat_norm_lt_one_of_finite_residueField (V := V) (E := E)
  have hp_norm : ‖(p : K₁)‖ < 1 := by rw [← map_natCast (algebraMap (DVRFrac V E) K₁) p, norm_algebraMap_isom]; exact hp_norm_dvr
  have hM := additive_isRestricted_eq_mulVec_of_nat_norm_lt_one p hp_pos hp_norm L_ser.1 hadd_L
  let M : Matrix (Fin g) (Fin g) K₁ := fun i j ↦ coeff (Finsupp.single j 1) (L_ser.1 i).1
  have hinj_M : ∀ z₁ z₂ : {z : Fin g → K₁ // ∀ i, ‖z i‖ ≤ r_s}, M *ᵥ z₁.1 = M *ᵥ z₂.1 → z₁ = z₂ := fun z₁ z₂ h12 ↦ by
    have hev : evL z₁.1 z₁.2 = evL z₂.1 z₂.2 := Subtype.ext <| funext fun i ↦ by
      change restrictedEval₂ _ _ _ _ (L_ser.1 i) = restrictedEval₂ _ _ _ _ (L_ser.1 i); rw [hM z₁ i, hM z₂ i, h12]
    have hu_eq : ιPts (u₁ ⟨torusExpPt ⟨z₁.1, fun i ↦ (z₁.2 i).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩) =
        ιPts (u₁ ⟨torusExpPt ⟨z₂.1, fun i ↦ (z₂.2 i).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩) := by
      rw [← hL_pt z₁.1 z₁.2, ← hL_pt z₂.1 z₂.2]; exact congrArg D.expPt hev
    exact Subtype.ext (congrArg (Subtype.val : {z : Fin g → K₁ // ∀ i, ‖z i‖ ≤ torusExpRadius K₁ g} → Fin g → K₁)
      (torusExpPt_injective (Subtype.mk.inj (hu₁_inj (ιPts.injective hu_eq)))))
  obtain ⟨_, ε₁, hε₁, hsurj_M⟩ := exists_ball_subset_range_of_injective_mulVec hr_s M hinj_M
  obtain ⟨r_in, δ_in, hr_in, hδ_in, hr_in_le, hδ_in_le, hlog_bd⟩ := D.exists_logOfAlg_norm_le (lt_min hε₁ D.hε)
  have : ProperSpace K₁ := FiniteDimensional.proper (DVRFrac V E) K₁
  have : Nonempty κ := ⟨(L.exists_landsIn (1 : Over.mk (𝟙 (Spec (CommRingCat.of K₁))) ⟶ A).left).choose⟩
  let gens : Fin (g + D.m) → Γ(A.left, G.W₀) := fun r ↦ Sum.elim (fun j ↦ D.C.evalHom (.X (.inl j))) (fun k ↦ D.C.evalHom (.X (.inr k))) (finSumFinEquiv.symm r)
  have hgens : Algebra.adjoin K₁ (Set.range gens) = ⊤ := by
    rw [eq_top_iff]; rintro s -; obtain ⟨Q, rfl⟩ := D.C.surj s
    induction Q using MvPolynomial.induction_on with
    | C c => simp [(Algebra.adjoin K₁ (Set.range gens)).algebraMap_mem c]
    | add a b ha hb => rw [map_add]; exact (Algebra.adjoin K₁ (Set.range gens)).add_mem ha hb
    | mul_X a e ha =>
      rw [map_mul]; refine (Algebra.adjoin K₁ (Set.range gens)).mul_mem ha (Algebra.subset_adjoin ⟨finSumFinEquiv e, ?_⟩)
      dsimp only [gens]; rw [finSumFinEquiv.symm_apply_apply]; cases e <;> rfl
  refine finite_quotient_of_open_chart_ball_of_properSpace A L hL G.W₀_affine G.e0_mem_W₀ G.eps G.fromSpec_eps gens hgens u₁.range
    ⟨min r_in δ_in, lt_min hr_in hδ_in, fun p hp ↦ ?_⟩
  have hp₁ : ∀ j, ‖p (D.C.evalHom (.X (.inl j))) - algebraMap K₁ K₁ (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ r_in := fun j ↦ by simpa [gens] using (hp (finSumFinEquiv (Sum.inl j))).trans (min_le_left _ _)
  have hp₂ : ∀ k, ‖p (D.C.evalHom (.X (.inr k))) - algebraMap K₁ K₁ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ δ_in := fun k ↦ by simpa [gens] using (hp (finSumFinEquiv (Sum.inr k))).trans (min_le_right _ _)
  let w := D.logOfAlg p (fun j ↦ (hp₁ j).trans hr_in_le) (fun k ↦ (hp₂ k).trans hδ_in_le)
  obtain ⟨z, hz, hMz⟩ := hsurj_M w.1 fun i ↦ (hlog_bd p hp₁ hp₂ i).trans (min_le_left _ _)
  have hevL_w : evL z hz = w := Subtype.ext <| funext fun i ↦ by change restrictedEval₂ _ _ _ _ (L_ser.1 i) = _; rw [hM ⟨z, hz⟩ i, hMz]
  refine ⟨⟨torusExpPt ⟨z, fun i ↦ (hz i).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩, ιPts.injective ?_⟩
  have hL_eq := (hL_pt z hz).symm.trans ((congrArg D.expPt hevL_w).trans (congrArg G.pointOfAlgHom (D.expAlg_logOfAlg p _ _)))
  have h1 : @Eq (Spec (CommRingCat.of K₁) ⟶ A.left) (G.pointOfAlgHom p).left (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ G.W₀_affine.fromSpec) := rfl
  have h2 : @Eq (Spec (CommRingCat.of K₁) ⟶ A.left) (Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ G.W₀_affine.fromSpec)
      (by rw [Category.assoc, A.hom.fromSpec_toSpec G.W₀_affine, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            show p.toRingHom.comp (algebraMap K₁ Γ(A.left, G.W₀)) = RingHom.id K₁ from RingHom.ext p.commutes, CommRingCat.ofHom_id, Spec.map_id]; rfl) :
      Over.mk (𝟙 (Spec (CommRingCat.of K₁))) ⟶ A).left (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ G.W₀_affine.fromSpec) := rfl
  exact hL_eq.trans (Over.OverMorphism.ext (h1.trans (h2.symm.trans (idToAlgPtsEquiv_left A _).symm)))

/-- Any injective homomorphism `u₁ : unitTorusSubgroup K₁ g →* A(K₁)` into a projective smooth
commutative group scheme over a finite extension `K₁` of `DVRFrac V E` that is locally analytic
near `1` into a `GroupChartAtOne` has finite index in `A(K₁)`. -/
theorem finite_quotient_of_analytic_unitTorus_hom
    {V E K₁ κ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Finite (IsLocalRing.ResidueField V)]
    [Field E] [Algebra V E] [IsFractionRing V E]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [CharZero K₁]
    [NormedAlgebra (DVRFrac V E) K₁] [Module.Finite (DVRFrac V E) K₁]
    [Fintype κ] {g : ℕ} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsCommMonObj A]
    (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom) {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init)
    (u₁ : unitTorusSubgroup K₁ g →* (Over.mk (𝟙 (Spec (CommRingCat.of K₁))) ⟶ A)) (hu₁_inj : Function.Injective u₁)
    (r_an : ℝ) (hr_an_pos : 0 < r_an) (hr_an : r_an ≤ torusExpRadius K₁ g)
    (ψ_u : letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K₁] IsRestricted.subring (R := K₁) (fun _ : Fin g ↦ r_an))
    (hψ_u : letI := A.hom.sectionsAlgebra G.W₀
      ∀ (z : Fin g → K₁) (hz : ∀ i, ‖z i‖ ≤ r_an),
        let ev_z : IsRestricted.subring (R := K₁) (fun _ : Fin g ↦ r_an) →ₐ[K₁] K₁ :=
          { restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) hz with commutes' := fun a ↦ by simp }
        @Eq (Spec (CommRingCat.of K₁) ⟶ A.left)
          (u₁ ⟨torusExpPt ⟨z, fun i ↦ (hz i).trans hr_an⟩, torusExpPt_mem_unitTorus _⟩).left (G.pointOfAlgHom (ev_z.comp ψ_u)).left) :
    Finite ((Over.mk (𝟙 (Spec (CommRingCat.of K₁))) ⟶ A) ⧸ u₁.range) := by
  let := A.hom.sectionsAlgebra G.W₀; obtain ⟨D⟩ := nonempty_analyticGroupLogData G
  let ιPts := idToAlgPtsEquiv A; have hr_an_fact : Fact (0 < r_an) := ⟨hr_an_pos⟩
  let ev₀ : TateBall (Fin g) (K := K₁) r_an →ₐ[K₁] K₁ := evalZeroAlg' hr_an_pos.le
  have hcc_ψu : ∀ s : Γ(A.left, G.W₀), constantCoeff (ψ_u s : MvPowerSeries (Fin g) K₁) = G.eps s := fun s ↦ by
    have h0 := hψ_u 0 (fun _ ↦ by simpa using hr_an_pos.le)
    have hpt0 : (⟨torusExpPt ⟨0, fun _ ↦ by simpa using torusExpRadius_pos.le⟩, torusExpPt_mem_unitTorus _⟩ : unitTorusSubgroup K₁ g) = 1 := Subtype.ext torusExpPt_zero
    have h1 : G.pointOfAlgHom (ev₀.comp ψ_u) = G.pointOfAlgHom ((Algebra.ofId K₁ K₁).comp G.eps) := by
      have h_lhs : G.pointOfAlgHom (ev₀.comp ψ_u) = ιPts (u₁ 1) :=
        Over.OverMorphism.ext ((hpt0 ▸ h0).symm.trans (idToAlgPtsEquiv_left A (u₁ 1)).symm)
      rw [h_lhs, map_one, map_one, G.pointOfAlgHom_comp_eps]
    have h2 := DFunLike.congr_fun (G.pointOfAlgHom_injective h1) s; dsimp only [AlgHom.comp_apply] at h2; rwa [evalZeroAlg'_apply] at h2
  let Mx := ∑ j : Fin g, ‖ψ_u (D.C.evalHom (.X (.inl j))) - algebraMap K₁ _ (G.eps (D.C.evalHom (.X (.inl j))))‖
  let Mz := ∑ k : Fin D.m, ‖ψ_u (D.C.evalHom (.X (.inr k))) - algebraMap K₁ _ (G.eps (D.C.evalHom (.X (.inr k))))‖
  have hMx : 0 ≤ Mx := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; have hMz : 0 ≤ Mz := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r_s : ℝ := min r_an (min (r_an * D.ε / (Mx + 1)) (r_an * D.δ_rad / (Mz + 1)))
  have hr_s : 0 < r_s := by have := D.hε; have := D.hδ_rad; positivity
  have hr_s_an : r_s ≤ r_an := min_le_left _ _; have hr_s_exp : r_s ≤ torusExpRadius K₁ g := hr_s_an.trans hr_an; have hr_s_fact : Fact (0 < r_s) := ⟨hr_s⟩
  let ψ_s : Γ(A.left, G.W₀) →ₐ[K₁] TateBall (Fin g) (K := K₁) r_s := (rescaleAlg' hr_s.le hr_s_an).comp ψ_u
  have hψ_s₁ : ∀ j, ‖ψ_s (D.C.evalHom (.X (.inl j))) - algebraMap K₁ _ (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ D.ε := fun j ↦
    (norm_rescaled_sub_eps_le hr_s_an ψ_u G.eps hcc_ψu _).trans <| mul_div_bound' hr_an_pos hMx D.hε.le (norm_nonneg _)
      (Finset.single_le_sum (f := fun l ↦ ‖ψ_u (D.C.evalHom (.X (.inl l))) - algebraMap K₁ _ (G.eps (D.C.evalHom (.X (.inl l))))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) ((min_le_right _ _).trans (min_le_left _ _))
  have hψ_s₂ : ∀ k, ‖ψ_s (D.C.evalHom (.X (.inr k))) - algebraMap K₁ _ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ D.δ_rad := fun k ↦
    (norm_rescaled_sub_eps_le hr_s_an ψ_u G.eps hcc_ψu _).trans <| mul_div_bound' hr_an_pos hMz D.hδ_rad.le (norm_nonneg _)
      (Finset.single_le_sum (f := fun l ↦ ‖ψ_u (D.C.evalHom (.X (.inr l))) - algebraMap K₁ _ (G.eps (D.C.evalHom (.X (.inr l))))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) ((min_le_right _ _).trans (min_le_right _ _))
  let L_ser := D.logOfAlg ψ_s hψ_s₁ hψ_s₂
  refine finite_quotient_of_analytic_log_ball (V := V) (E := E) A L hL D u₁ hu₁_inj hr_s hr_s_exp L_ser fun z hz ↦ ?_
  let ev_s : TateBall (Fin g) (K := K₁) r_s →ₐ[K₁] K₁ := { restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) hz with commutes' := fun _ ↦ by simp }
  let ev_an : TateBall (Fin g) (K := K₁) r_an →ₐ[K₁] K₁ := { restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) (fun i ↦ (hz i).trans hr_s_an) with commutes' := fun _ ↦ by simp }
  have hcomp_s : ev_s.comp ψ_s = ev_an.comp ψ_u := by ext s; exact restrictedEval₂_congr' (RingHom.id K₁) (fun _ ↦ le_rfl) rfl _ _ _ _ rfl
  have hevL_log : (⟨fun i ↦ restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) hz (L_ser.1 i), fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (L_ser.2 i)⟩ :
      {t : Fin g → K₁ // ∀ i, ‖t i‖ ≤ D.ε}) = D.logOfAlg (ev_s.comp ψ_s) _ _ :=
    (D.logOfAlg_comp ev_s (fun b ↦ norm_restrictedEval₂_le _ _ _ _ b) ψ_s hψ_s₁ hψ_s₂).symm
  have hpt : D.expPt ⟨fun i ↦ restrictedEval₂ (RingHom.id K₁) z (fun _ ↦ le_rfl) hz (L_ser.1 i),
      fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (L_ser.2 i)⟩ = G.pointOfAlgHom (ev_an.comp ψ_u) :=
    (congrArg D.expPt hevL_log).trans (congrArg G.pointOfAlgHom ((D.expAlg_logOfAlg (ev_s.comp ψ_s) _ _).trans hcomp_s))
  exact Over.OverMorphism.ext ((congrArg (fun q : Over.mk (Spec.algebraMap K₁ K₁) ⟶ A ↦ (q.left : Spec (CommRingCat.of K₁) ⟶ A.left)) hpt).trans
    ((hψ_u z (fun i ↦ (hz i).trans hr_s_an)).symm.trans (idToAlgPtsEquiv_left A (u₁ ⟨torusExpPt ⟨z, fun i ↦ (hz i).trans hr_s_exp⟩, torusExpPt_mem_unitTorus _⟩)).symm))

end MainTheorem

end Lib.AlgebraicGeometry.Degeneration
