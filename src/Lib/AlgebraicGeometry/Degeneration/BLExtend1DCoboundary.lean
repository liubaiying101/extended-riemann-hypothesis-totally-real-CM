module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundaryBase
import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
import Lib.AlgebraicGeometry.Degeneration.BoxProjectiveTrivialize
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # BL84 Coboundary Extension Step (`BLExtend1DCoboundary`) -/
@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section Extension1D
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private lemma exists_shrink_landsIn_groupChart {g d : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init)
    {r₀ : PolyannulusRadii d} (hr₀ : PolyannulusRadii.unit d ≤ r₀) (u : Over.mk (Spec.algebraMap K (Polyannulus K d r₀)) ⟶ A)
    (hp₀ : ∃ p₀ : (letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K] Polyannulus K d (PolyannulusRadii.unit d)), specOver (Polyannulus.restrict hr₀) ≫ u = G.pointOfAlgHom p₀) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii d) (_hr_u : PolyannulusRadii.unit d ≤ r) (hr_le : r ≤ r₀),
      (∀ j, δ ≤ r.ρ j ∧ r.R j ≤ δ⁻¹) → ∃ p : (letI := A.hom.sectionsAlgebra G.W₀; Γ(A.left, G.W₀) →ₐ[K] Polyannulus K d r), specOver (Polyannulus.restrict hr_le) ≫ u = G.pointOfAlgHom p := by
  let := A.hom.sectionsAlgebra G.W₀; obtain ⟨p₀, hp₀_eq⟩ := hp₀
  let R₀ := Polyannulus K d r₀; let R₁ := Polyannulus K d (PolyannulusRadii.unit d); let res := Polyannulus.restrict (K := K) hr₀; let U : (Spec (.of R₀)).Opens := u.left ⁻¹ᵁ G.W₀
  have hspan_top : Ideal.span (res '' {a : R₀ | PrimeSpectrum.basicOpen a ≤ U}) = ⊤ := by
    by_contra hne; obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmem : Spec.map (CommRingCat.ofHom res.toRingHom) ⟨m, hm_max.isPrime⟩ ∈ U := by
      change (Spec.map (CommRingCat.ofHom res.toRingHom) ≫ u.left) _ ∈ G.W₀
      rw [show Spec.map (CommRingCat.ofHom res.toRingHom) ≫ u.left = (G.pointOfAlgHom p₀).left from congrArg Over.Hom.left hp₀_eq]
      exact G.W₀_affine.range_fromSpec.subset ⟨Spec.map (CommRingCat.ofHom p₀.toRingHom) ⟨m, hm_max.isPrime⟩, rfl⟩
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha_mem, haU⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmem U.isOpen
    exact ha_mem (hle (Ideal.subset_span ⟨a, haU, rfl⟩))
  obtain ⟨k, w, g_a, hsum⟩ := Submodule.mem_span_set'.mp (show (1 : R₁) ∈ Ideal.span _ by rw [hspan_top]; trivial)
  choose a haU ha_eq using fun t : Fin k ↦ (g_a t).2
  choose S hS using fun t : Fin k ↦ exists_finset_norm_sub_laurentTrunc_lt (w t) (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (add_pos_of_nonneg_of_pos (norm_nonneg (res (a t))) one_pos))
  let f : R₀ := ∑ t : Fin k, laurentTrunc (S t) (w t) r₀ * a t
  have hfU : PrimeSpectrum.basicOpen f ≤ U := fun 𝔭 h𝔭f ↦ by by_contra h𝔭U; exact h𝔭f (Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_left _ _ (by by_contra ha'; exact h𝔭U (haU t ha')))
  have hres_f : ‖res (1 - f)‖ < 1 / 2 := by
    have h1 : res (1 - f) = ∑ t : Fin k, (w t - laurentTrunc (S t) (w t) (PolyannulusRadii.unit d)) * res (a t) := by
      rw [map_sub, map_one, show (1 : R₁) = ∑ t : Fin k, w t * res (a t) from by simpa [ha_eq, smul_eq_mul] using hsum.symm]
      simp only [f, map_sum, map_mul, res, restrict_laurentTrunc, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [h1]; refine norm_finset_sum_lt Finset.univ _ (by norm_num) fun t _ ↦ (norm_mul_le _ _).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right (hS t).le (norm_nonneg _)).trans_lt <| (mul_lt_mul_of_pos_left (lt_add_of_pos_right ‖res (a t)‖ one_pos) (div_pos (by norm_num) (by positivity))).trans_eq (div_mul_cancel₀ _ (by positivity))
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_delta_norm_restrict_lt hr₀ (1 - f) hres_f; refine ⟨δ, hδ, fun r hr_u hr_le hr_δ ↦ ?_⟩
  have hfu : IsUnit (Polyannulus.restrict hr_le f) := by simpa [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (by simpa [map_sub, map_one] using (hδ_lt r hr_u hr_le hr_δ).trans (by norm_num) : ‖1 - Polyannulus.restrict hr_le f‖ < 1)
  have hrange : Set.range (specOver (Polyannulus.restrict hr_le) ≫ u).left ⊆ Set.range G.W₀_affine.fromSpec := by
    rintro _ ⟨x, rfl⟩; rw [G.W₀_affine.range_fromSpec]; exact hfU fun hmem ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hfu)
  let l := IsOpenImmersion.lift G.W₀_affine.fromSpec (specOver (Polyannulus.restrict hr_le) ≫ u).left hrange; have hl_fac : l ≫ G.W₀_affine.fromSpec = (specOver (Polyannulus.restrict hr_le) ≫ u).left := IsOpenImmersion.lift_fac _ _ _
  have hl_over : l ≫ Spec.algebraMap K Γ(A.left, G.W₀) = Spec.algebraMap K (Polyannulus K d r) := by
    change l ≫ Spec.map (CommRingCat.ofHom (@algebraMap K Γ(A.left, G.W₀) _ _ (A.hom.sectionsAlgebra G.W₀))) = _; rw [← A.hom.fromSpec_toSpec G.W₀_affine, ← Category.assoc, hl_fac, Over.w (specOver (Polyannulus.restrict hr_le) ≫ u)]; rfl
  refine ⟨Spec.homEquivAlgHom ⟨l, hl_over⟩, Over.OverMorphism.ext ?_⟩
  change _ = Spec.map (CommRingCat.ofHom (Spec.homEquivAlgHom ⟨l, hl_over⟩).toRingHom) ≫ G.W₀_affine.fromSpec
  rw [show Spec.map (CommRingCat.ofHom (Spec.homEquivAlgHom ⟨l, hl_over⟩).toRingHom) = l by rw [← Spec.homEquivAlgHom_symm_apply_val, Equiv.symm_apply_apply], hl_fac]

private lemma exists_shrink_eq_one_of_restrict_eq_one {g d : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init)
    {r₀ : PolyannulusRadii d} (hr₀ : PolyannulusRadii.unit d ≤ r₀) (u : Over.mk (Spec.algebraMap K (Polyannulus K d r₀)) ⟶ A) (h1 : specOver (Polyannulus.restrict hr₀) ≫ u = 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii d) (_hr_u : PolyannulusRadii.unit d ≤ r) (hr_le : r ≤ r₀),
      (∀ j, δ ≤ r.ρ j ∧ r.R j ≤ δ⁻¹) → specOver (Polyannulus.restrict hr_le) ≫ u = 1 := by
  let := A.hom.sectionsAlgebra G.W₀
  obtain ⟨δ, hδ, hG⟩ := exists_shrink_landsIn_groupChart G hr₀ u ⟨(Algebra.ofId K _).comp G.eps, by rw [h1, G.pointOfAlgHom_comp_eps]⟩
  refine ⟨δ, hδ, fun r hr_u hr_le hr_δ ↦ ?_⟩; obtain ⟨p, hp⟩ := hG r hr_u hr_le hr_δ
  have hpu : (Polyannulus.restrict hr_u).comp p = (Algebra.ofId K _).comp G.eps := G.pointOfAlgHom_injective <| by
    rw [← specOver_comp_pointOfAlgHom, ← hp, ← Category.assoc, specOver_comp, Polyannulus.restrict_comp, h1, G.pointOfAlgHom_comp_eps]
  rw [hp, show p = (Algebra.ofId K _).comp G.eps from AlgHom.ext fun s ↦ Polyannulus.restrict_injective hr_u (by rw [← AlgHom.comp_apply, hpu]; rfl), G.pointOfAlgHom_comp_eps]

private lemma restrict_comp_mul_inl_inr {g : ℕ} {r₁ r₂ r₃ : PolyannulusRadii g} {r₁' : PolyannulusRadii (g + g)} (h12 : r₁ ≤ r₂) (h23m : r₂.mul r₂ ≤ r₃) (h23 : r₂ ≤ r₃)
    (h1' : r₁' ≤ r₁.append r₁) (h12' : r₁' ≤ r₂.append r₂) :
    ((Polyannulus.restrict (K := K) h12').comp ((Polyannulus.mulPullback r₂).comp (Polyannulus.restrict h23m)) = ((Polyannulus.restrict h1').comp (Polyannulus.mulPullback r₁)).comp (Polyannulus.restrict ((PolyannulusRadii.mul_le_mul h12 h12).trans h23m))) ∧
    ((Polyannulus.restrict (K := K) h12').comp ((Polyannulus.inl r₂ r₂).comp (Polyannulus.restrict h23)) = ((Polyannulus.restrict h1').comp (Polyannulus.inl r₁ r₁)).comp (Polyannulus.restrict (h12.trans h23))) ∧
    ((Polyannulus.restrict (K := K) h12').comp ((Polyannulus.inr r₂ r₂).comp (Polyannulus.restrict h23)) = ((Polyannulus.restrict h1').comp (Polyannulus.inr r₁ r₁)).comp (Polyannulus.restrict (h12.trans h23))) := by
  refine ⟨AlgHom.ext fun _ ↦ rfl, AlgHom.ext fun f ↦ Polyannulus.ext fun k ↦ ?_, AlgHom.ext fun f ↦ Polyannulus.ext fun k ↦ ?_⟩
  · obtain ⟨m, n, rfl⟩ := eq_append k; change (Polyannulus.inl r₂ r₂ _).coeff (Fin.append m n) = (Polyannulus.inl r₁ r₁ _).coeff (Fin.append m n); simp [Polyannulus.inl_coeff]
  · obtain ⟨m, n, rfl⟩ := eq_append k; change (Polyannulus.inr r₂ r₂ _).coeff (Fin.append m n) = (Polyannulus.inr r₁ r₁ _).coeff (Fin.append m n); simp [Polyannulus.inr_coeff]

private lemma norm_sub_le_max_of_ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max a (-b)).trans (by rw [norm_neg])

/-- **BL84 Coboundary Step (`g_dim = 1`)**: turns an approximate 1D extension `ũ` of `u₁` (within `r_cob` of `u₁` on `unit 1`) into an exact thickened group homomorphism `u_thick`. -/
theorem exists_exact_1D_extension_of_approx [CharZero K] {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A]
    {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init) (D : AnalyticGroupLogData K g A G) {r_cob : ℝ}
    (hr_cob : ∀ (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
      (t : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}), (∀ i, ‖t.1 i‖ ≤ r_cob) →
        (letI := A.hom.sectionsAlgebra G.W₀; ∀ j : Fin g, ‖D.expAlg t (D.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inl j))))‖ < D.ε) ∧
        (letI := A.hom.sectionsAlgebra G.W₀; ∀ k : Fin D.m, ‖D.expAlg t (D.C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inr k))))‖ < D.δ_rad))
    (hr_cob_lt : r_cob < D.ε) {r₀ : PolyannulusRadii 1} (hr₀_unit : PolyannulusRadii.unit 1 ≤ r₀) (hr₀_strict : r₀.ρ 0 < 1 ∧ 1 < r₀.R 0)
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (hu₁_hom : IsPolyannulusGroupHom (r := PolyannulusRadii.unit 1) (r_h := PolyannulusRadii.unit 1) (by intro i; simp [PolyannulusRadii.unit, PolyannulusRadii.mul]) le_rfl u₁)
    (u_til : Over.mk (Spec.algebraMap K (Polyannulus K 1 r₀)) ⟶ A)
    (β : {t : Fin g → Polyannulus K 1 (PolyannulusRadii.unit 1) // ∀ i, ‖t i‖ ≤ D.ε}) (hβ_le : ∀ i, ‖β.1 i‖ ≤ r_cob)
    (happrox : specOver (Polyannulus.restrict hr₀_unit) ≫ u_til = u₁ * D.expPt β) :
    ∃ (r₁ r_half : PolyannulusRadii 1) (hr₁_u : PolyannulusRadii.unit 1 ≤ r₁) (hr_hmul : r_half.mul r_half ≤ r₁) (hr_hle : r_half ≤ r₁),
      (r₁.ρ 0 < 1 ∧ 1 < r₁.R 0) ∧ (r_half.ρ 0 < 1 ∧ 1 < r_half.R 0) ∧
      ∃ u_thick : Over.mk (Spec.algebraMap K (Polyannulus K 1 r₁)) ⟶ A,
        specOver (Polyannulus.restrict hr₁_u) ≫ u_thick = u₁ ∧ IsPolyannulusGroupHom hr_hmul hr_hle u_thick := by
  let := A.hom.sectionsAlgebra G.W₀
  let q₀ : ℝ := max (r₀.ρ 0) (r₀.R 0)⁻¹; have hq₀0 : 0 < q₀ := lt_of_lt_of_le (r₀.pos 0) (le_max_left _ _); have hq₀1 : q₀ < 1 := max_lt hr₀_strict.1 ((inv_lt_one₀ (zero_lt_one.trans hr₀_strict.2)).mpr hr₀_strict.2)
  let q_s : ℝ := Real.sqrt q₀; have hqs0 : 0 < q_s := Real.sqrt_pos.mpr hq₀0; have hqs1 : q_s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq₀0.le hq₀1
  have hq₀_le_qs : q₀ ≤ q_s := by nlinarith [Real.mul_self_sqrt hq₀0.le]
  let r_s := symRadii 1 hqs0 hqs1
  have hr_s_mul : r_s.mul r_s ≤ r₀ := fun i ↦ by fin_cases i; exact ⟨by change r₀.ρ 0 ≤ q_s * q_s; rw [Real.mul_self_sqrt hq₀0.le]; exact le_max_left _ _, by change q_s⁻¹ * q_s⁻¹ ≤ r₀.R 0; rw [← mul_inv, Real.mul_self_sqrt hq₀0.le]; exact (inv_le_comm₀ (zero_lt_one.trans hr₀_strict.2) hq₀0).mp (le_max_right _ _)⟩
  have hr_s_le : r_s ≤ r₀ := fun i ↦ by fin_cases i; exact ⟨(le_max_left _ _).trans hq₀_le_qs, (inv_le_comm₀ (zero_lt_one.trans hr₀_strict.2) hqs0).mp ((le_max_right _ _).trans hq₀_le_qs)⟩
  let u1_le_u1m : (PolyannulusRadii.unit 1).mul (PolyannulusRadii.unit 1) ≤ PolyannulusRadii.unit 1 := fun _ ↦ by simp [PolyannulusRadii.unit, PolyannulusRadii.mul]
  let u2_le_u1a : PolyannulusRadii.unit (1 + 1) ≤ (PolyannulusRadii.unit 1).append (PolyannulusRadii.unit 1) :=
    Fin.addCases (fun _ ↦ by simp only [PolyannulusRadii.append_ρ_castAdd, PolyannulusRadii.append_R_castAdd, PolyannulusRadii.unit, le_rfl, and_self])
      (fun _ ↦ by simp only [PolyannulusRadii.append_ρ_natAdd, PolyannulusRadii.append_R_natAdd, PolyannulusRadii.unit, le_rfl, and_self])
  have hu2_sym {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : PolyannulusRadii.unit (1 + 1) ≤ (symRadii 1 hq0 hq1).append (symRadii 1 hq0 hq1) :=
    u2_le_u1a.trans (PolyannulusRadii.append_le_append (unit_le_symRadii 1 hq0 hq1) (unit_le_symRadii 1 hq0 hq1))
  have hsym_δ {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ0 : 0 < δ) (hδq : δ ≤ q) : ∀ j, δ ≤ ((symRadii 1 hq0 hq1).append (symRadii 1 hq0 hq1)).ρ j ∧ ((symRadii 1 hq0 hq1).append (symRadii 1 hq0 hq1)).R j ≤ δ⁻¹ :=
    Fin.addCases (fun _ ↦ by simp only [PolyannulusRadii.append_ρ_castAdd, PolyannulusRadii.append_R_castAdd, symRadii]; exact ⟨hδq, inv_anti₀ hδ0 hδq⟩)
      (fun _ ↦ by simp only [PolyannulusRadii.append_ρ_natAdd, PolyannulusRadii.append_R_natAdd, symRadii]; exact ⟨hδq, inv_anti₀ hδ0 hδq⟩)
  let m_u := (Polyannulus.restrict (K := K) u2_le_u1a).comp ((Polyannulus.mulPullback (PolyannulusRadii.unit 1)).comp (Polyannulus.restrict u1_le_u1m))
  let l_u := (Polyannulus.restrict (K := K) u2_le_u1a).comp (Polyannulus.inl (PolyannulusRadii.unit 1) (PolyannulusRadii.unit 1))
  let r_u := (Polyannulus.restrict (K := K) u2_le_u1a).comp (Polyannulus.inr (PolyannulusRadii.unit 1) (PolyannulusRadii.unit 1))
  have hm_bd (p : Polyannulus K 1 (PolyannulusRadii.unit 1)) : ‖m_u p‖ ≤ ‖p‖ := (Polyannulus.norm_restrict_le u2_le_u1a _).trans ((Polyannulus.norm_mulPullback_le _ _).trans (Polyannulus.norm_restrict_le u1_le_u1m p))
  have hl_bd (p : Polyannulus K 1 (PolyannulusRadii.unit 1)) : ‖l_u p‖ ≤ ‖p‖ := (Polyannulus.norm_restrict_le u2_le_u1a _).trans (Polyannulus.norm_inl_le _ _ p)
  have hr_bd (p : Polyannulus K 1 (PolyannulusRadii.unit 1)) : ‖r_u p‖ ≤ ‖p‖ := (Polyannulus.norm_restrict_le u2_le_u1a _).trans (Polyannulus.norm_inr_le _ _ p)
  have hu1_m : specOver m_u ≫ u₁ = (specOver l_u ≫ u₁) * (specOver r_u ≫ u₁) := by
    have := congrArg (specOver (Polyannulus.restrict u2_le_u1a) ≫ ·) hu₁_hom; simpa only [← Category.assoc, specOver_comp, specOver_comp_mul, m_u, l_u, r_u, Polyannulus.restrict_id, AlgHom.comp_id] using this
  let c : Over.mk (Spec.algebraMap K (Polyannulus K (1 + 1) (r_s.append r_s))) ⟶ A :=
    (specOver ((Polyannulus.mulPullback r_s).comp (Polyannulus.restrict hr_s_mul)) ≫ u_til) * (specOver ((Polyannulus.inl r_s r_s).comp (Polyannulus.restrict hr_s_le)) ≫ u_til)⁻¹ * (specOver ((Polyannulus.inr r_s r_s).comp (Polyannulus.restrict hr_s_le)) ≫ u_til)⁻¹
  let γ₁ : {t : Fin g → Polyannulus K (1 + 1) (PolyannulusRadii.unit (1 + 1)) // ∀ i, ‖t i‖ ≤ D.ε} :=
    ⟨fun i ↦ m_u (β.1 i) - l_u (β.1 i) - r_u (β.1 i), fun i ↦ (norm_sub_le_max_of_ultra _ _).trans <| max_le ((norm_sub_le_max_of_ultra _ _).trans (max_le ((hm_bd _).trans (β.2 i)) ((hl_bd _).trans (β.2 i)))) ((hr_bd _).trans (β.2 i))⟩
  have hγ₁_cob (i : Fin g) : ‖γ₁.1 i‖ ≤ r_cob := (norm_sub_le_max_of_ultra _ _).trans <| max_le ((norm_sub_le_max_of_ultra _ _).trans (max_le ((hm_bd _).trans (hβ_le i)) ((hl_bd _).trans (hβ_le i)))) ((hr_bd _).trans (hβ_le i))
  have hc_unit : specOver (Polyannulus.restrict (hu2_sym hqs0 hqs1)) ≫ c = D.expPt γ₁ := by
    obtain ⟨h1, h2, h3⟩ := restrict_comp_mul_inl_inr (K := K) (r₂ := r_s) (unit_le_symRadii 1 hqs0 hqs1) hr_s_mul hr_s_le u2_le_u1a (hu2_sym hqs0 hqs1)
    have h1' : (Polyannulus.restrict (hu2_sym hqs0 hqs1)).comp ((Polyannulus.mulPullback r_s).comp (Polyannulus.restrict hr_s_mul)) = m_u.comp (Polyannulus.restrict hr₀_unit) := h1
    have h2' : (Polyannulus.restrict (hu2_sym hqs0 hqs1)).comp ((Polyannulus.inl r_s r_s).comp (Polyannulus.restrict hr_s_le)) = l_u.comp (Polyannulus.restrict hr₀_unit) := h2
    have h3' : (Polyannulus.restrict (hu2_sym hqs0 hqs1)).comp ((Polyannulus.inr r_s r_s).comp (Polyannulus.restrict hr_s_le)) = r_u.comp (Polyannulus.restrict hr₀_unit) := h3
    simp only [c, specOver_comp_mul, specOver_comp_inv, ← Category.assoc, specOver_comp, h1', h2', h3']
    rw [← specOver_comp m_u, ← specOver_comp l_u, ← specOver_comp r_u]
    simp only [Category.assoc, happrox, specOver_comp_mul, hu1_m, specOver_comp_expPt D m_u hm_bd β, specOver_comp_expPt D l_u hl_bd β, specOver_comp_expPt D r_u hr_bd β]
    have hcancel (a b e₁ e₂ e₃ : Over.mk (Spec.algebraMap K (Polyannulus K (1 + 1) (PolyannulusRadii.unit (1 + 1)))) ⟶ A) : (a * b * e₁) * (a * e₂)⁻¹ * (b * e₃)⁻¹ = e₁ * e₂⁻¹ * e₃⁻¹ := by
      calc (a * b * e₁) * (a * e₂)⁻¹ * (b * e₃)⁻¹ = (a * a⁻¹) * (b * b⁻¹) * (e₁ * e₂⁻¹ * e₃⁻¹) := by rw [mul_inv_rev, mul_inv_rev]; ac_rfl
        _ = e₁ * e₂⁻¹ * e₃⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    rw [hcancel, D.expPt_inv, D.expPt_inv, expPt_mul', expPt_mul']; congr 1; apply Subtype.ext; ext i; simp [γ₁, sub_eq_add_neg]
  obtain ⟨δ₁, hδ₁, hG₁⟩ := exists_shrink_landsIn_groupChart G (hu2_sym hqs0 hqs1) c ⟨D.expAlg γ₁, hc_unit⟩
  let q' : ℝ := max δ₁ q_s; have hq'0 : 0 < q' := lt_of_lt_of_le hδ₁.1 (le_max_left _ _); have hq'1 : q' < 1 := max_lt hδ₁.2 hqs1
  let r' := symRadii 1 hq'0 hq'1; have hr'_le : r' ≤ r_s := symRadii_le 1 hqs0 hqs1 hq'0 hq'1 (le_max_right _ _)
  obtain ⟨p_c, hp_c⟩ := hG₁ (r'.append r') (hu2_sym hq'0 hq'1) (PolyannulusRadii.append_le_append hr'_le hr'_le) (hsym_δ hq'0 hq'1 hδ₁.1 (le_max_left _ _))
  have hp_c_unit : (Polyannulus.restrict (hu2_sym hq'0 hq'1)).comp p_c = D.expAlg γ₁ := G.pointOfAlgHom_injective <| by rw [← specOver_comp_pointOfAlgHom, ← hp_c, ← Category.assoc, specOver_comp, Polyannulus.restrict_comp, hc_unit]; rfl
  obtain ⟨hγ₁x, hγ₁z⟩ := hr_cob _ γ₁ hγ₁_cob
  obtain ⟨δ₂x, hδ₂x, hbd_x⟩ := exists_delta_forall_norm_restrict_lt (hu2_sym hq'0 hq'1) (fun j : Fin g ↦ p_c (D.C.evalHom (.X (.inl j))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j))))) fun j ↦ by rw [map_sub, AlgHom.commutes, ← AlgHom.comp_apply, hp_c_unit]; exact hγ₁x j
  obtain ⟨δ₂z, hδ₂z, hbd_z⟩ := exists_delta_forall_norm_restrict_lt (hu2_sym hq'0 hq'1) (fun k : Fin D.m ↦ p_c (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))) fun k ↦ by rw [map_sub, AlgHom.commutes, ← AlgHom.comp_apply, hp_c_unit]; exact hγ₁z k
  let q'' : ℝ := max q' (max δ₂x δ₂z); have hq''0 : 0 < q'' := lt_of_lt_of_le hq'0 (le_max_left _ _); have hq''1 : q'' < 1 := max_lt hq'1 (max_lt hδ₂x.2 hδ₂z.2)
  let r'' := symRadii 1 hq''0 hq''1; have hr''_le : r'' ≤ r' := symRadii_le 1 hq'0 hq'1 hq''0 hq''1 (le_max_left _ _)
  let p_c'' := (Polyannulus.restrict (PolyannulusRadii.append_le_append hr''_le hr''_le)).comp p_c
  have hp_c''_x (j : Fin g) : ‖p_c'' (D.C.evalHom (.X (.inl j))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inl j))))‖ ≤ D.ε := by
    have h := (hbd_x (r''.append r'') (hu2_sym hq''0 hq''1) (PolyannulusRadii.append_le_append hr''_le hr''_le) (hsym_δ hq''0 hq''1 hδ₂x.1 ((le_max_left _ _).trans (le_max_right _ _))) j).le
    rw [map_sub, AlgHom.commutes] at h; exact h
  have hp_c''_z (k : Fin D.m) : ‖p_c'' (D.C.evalHom (.X (.inr k))) - algebraMap K _ (G.eps (D.C.evalHom (.X (.inr k))))‖ ≤ D.δ_rad := by
    have h := (hbd_z (r''.append r'') (hu2_sym hq''0 hq''1) (PolyannulusRadii.append_le_append hr''_le hr''_le) (hsym_δ hq''0 hq''1 hδ₂z.1 ((le_max_right _ _).trans (le_max_right _ _))) k).le
    rw [map_sub, AlgHom.commutes] at h; exact h
  let γ := D.logOfAlg p_c'' hp_c''_x hp_c''_z
  have hγ_unit : (⟨fun i ↦ Polyannulus.restrict (hu2_sym hq''0 hq''1) (γ.1 i), fun i ↦ (Polyannulus.norm_restrict_le _ _).trans (γ.2 i)⟩ : {t : Fin g → Polyannulus K (1 + 1) (PolyannulusRadii.unit (1 + 1)) // ∀ i, ‖t i‖ ≤ D.ε}) = γ₁ :=
    D.expPt_injective <| by rw [← specOver_comp_expPt D _ (Polyannulus.norm_restrict_le (hu2_sym hq''0 hq''1)), AnalyticGroupLogData.expPt, D.expAlg_logOfAlg, specOver_comp_pointOfAlgHom]; dsimp only [p_c'']; rw [← AlgHom.comp_assoc, Polyannulus.restrict_comp, hp_c_unit]; rfl
  choose β' hβ'_coeff using fun i : Fin g ↦ exists_polyannulus_mul_of_coboundary (-γ.1 i) (β.1 i) fun m n ↦ by
    have hc : (γ.1 i).coeff (Fin.append m n) = (γ₁.1 i).coeff (Fin.append m n) := congrArg (fun f : Polyannulus K (1 + 1) (PolyannulusRadii.unit (1 + 1)) ↦ f.coeff (Fin.append m n)) (congrFun (congrArg Subtype.val hγ_unit) i)
    rw [Polyannulus.neg_coeff, hc]; simp only [γ₁, Polyannulus.sub_coeff, m_u, l_u, r_u, AlgHom.comp_apply, Polyannulus.restrict_coeff, Polyannulus.mulPullback_coeff, Polyannulus.inl_coeff, Polyannulus.inr_coeff]; ring
  have hu1_le_r''m : PolyannulusRadii.unit 1 ≤ r''.mul r'' := PolyannulusRadii.unit_le_mul (unit_le_symRadii 1 hq''0 hq''1)
  obtain ⟨δ₃, hδ₃, hbd_β⟩ := exists_delta_forall_norm_restrict_lt hu1_le_r''m β' fun i ↦ by have : Polyannulus.restrict hu1_le_r''m (β' i) = β.1 i := Polyannulus.ext (hβ'_coeff i); rw [this]; exact (hβ_le i).trans_lt hr_cob_lt
  let q₁ : ℝ := max q'' δ₃; have hq₁0 : 0 < q₁ := lt_of_lt_of_le hq''0 (le_max_left _ _); have hq₁1 : q₁ < 1 := max_lt hq''1 hδ₃.2; let r₁ := symRadii 1 hq₁0 hq₁1
  have hr₁_le_r''m : r₁ ≤ r''.mul r'' := fun _ ↦ ⟨by change q'' * q'' ≤ q₁; nlinarith [le_max_left q'' δ₃], by change q₁⁻¹ ≤ q''⁻¹ * q''⁻¹; nlinarith [inv_anti₀ hq''0 (le_max_left q'' δ₃), (one_le_inv₀ hq''0).mpr hq''1.le]⟩
  have hr₁_le_r₀ : r₁ ≤ r₀ := (symRadii_le 1 hq''0 hq''1 hq₁0 hq₁1 (le_max_left _ _)).trans (hr''_le.trans (hr'_le.trans hr_s_le))
  let β₁ : {t : Fin g → Polyannulus K 1 r₁ // ∀ i, ‖t i‖ ≤ D.ε} := ⟨fun i ↦ Polyannulus.restrict hr₁_le_r''m (β' i), fun i ↦ (hbd_β r₁ (unit_le_symRadii 1 hq₁0 hq₁1) hr₁_le_r''m (fun _ ↦ ⟨le_max_right _ _, inv_anti₀ hδ₃.1 (le_max_right _ _)⟩) i).le⟩
  let u_thick : Over.mk (Spec.algebraMap K (Polyannulus K 1 r₁)) ⟶ A := (specOver (Polyannulus.restrict hr₁_le_r₀) ≫ u_til) * (D.expPt β₁)⁻¹
  have hu_thick_unit : specOver (Polyannulus.restrict (unit_le_symRadii 1 hq₁0 hq₁1)) ≫ u_thick = u₁ := by
    have hβ₁_u : (⟨fun i ↦ Polyannulus.restrict (unit_le_symRadii 1 hq₁0 hq₁1) (β₁.1 i), fun i ↦ (Polyannulus.norm_restrict_le _ _).trans (β₁.2 i)⟩ : {t : Fin g → Polyannulus K 1 (PolyannulusRadii.unit 1) // ∀ i, ‖t i‖ ≤ D.ε}) = β := Subtype.ext (funext fun i ↦ Polyannulus.ext (hβ'_coeff i))
    rw [specOver_comp_mul, specOver_comp_inv, ← Category.assoc, specOver_comp, Polyannulus.restrict_comp, happrox, specOver_comp_expPt D _ (Polyannulus.norm_restrict_le _) β₁, hβ₁_u, mul_inv_cancel_right]
  let q_sq : ℝ := Real.sqrt q₁; have hqsq0 : 0 < q_sq := Real.sqrt_pos.mpr hq₁0; have hqsq1 : q_sq < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq₁0.le hq₁1
  let r_sq := symRadii 1 hqsq0 hqsq1
  have hr_sq_mul : r_sq.mul r_sq ≤ r₁ := fun _ ↦ ⟨by change q₁ ≤ q_sq * q_sq; rw [Real.mul_self_sqrt hq₁0.le], by change q_sq⁻¹ * q_sq⁻¹ ≤ q₁⁻¹; rw [← mul_inv, Real.mul_self_sqrt hq₁0.le]⟩
  have hr_sq_le : r_sq ≤ r₁ := symRadii_le 1 hq₁0 hq₁1 hqsq0 hqsq1 (by nlinarith [Real.mul_self_sqrt hq₁0.le])
  let d_err : Over.mk (Spec.algebraMap K (Polyannulus K (1 + 1) (r_sq.append r_sq))) ⟶ A :=
    (specOver ((Polyannulus.mulPullback r_sq).comp (Polyannulus.restrict hr_sq_mul)) ≫ u_thick) * (specOver ((Polyannulus.inl r_sq r_sq).comp (Polyannulus.restrict hr_sq_le)) ≫ u_thick)⁻¹ * (specOver ((Polyannulus.inr r_sq r_sq).comp (Polyannulus.restrict hr_sq_le)) ≫ u_thick)⁻¹
  have hd_unit : specOver (Polyannulus.restrict (hu2_sym hqsq0 hqsq1)) ≫ d_err = 1 := by
    obtain ⟨h1, h2, h3⟩ := restrict_comp_mul_inl_inr (K := K) (r₂ := r_sq) (unit_le_symRadii 1 hqsq0 hqsq1) hr_sq_mul hr_sq_le u2_le_u1a (hu2_sym hqsq0 hqsq1)
    have h1' : (Polyannulus.restrict (hu2_sym hqsq0 hqsq1)).comp ((Polyannulus.mulPullback r_sq).comp (Polyannulus.restrict hr_sq_mul)) = m_u.comp (Polyannulus.restrict (unit_le_symRadii 1 hq₁0 hq₁1)) := h1
    have h2' : (Polyannulus.restrict (hu2_sym hqsq0 hqsq1)).comp ((Polyannulus.inl r_sq r_sq).comp (Polyannulus.restrict hr_sq_le)) = l_u.comp (Polyannulus.restrict (unit_le_symRadii 1 hq₁0 hq₁1)) := h2
    have h3' : (Polyannulus.restrict (hu2_sym hqsq0 hqsq1)).comp ((Polyannulus.inr r_sq r_sq).comp (Polyannulus.restrict hr_sq_le)) = r_u.comp (Polyannulus.restrict (unit_le_symRadii 1 hq₁0 hq₁1)) := h3
    simp only [d_err, specOver_comp_mul, specOver_comp_inv, ← Category.assoc, specOver_comp, h1', h2', h3']
    rw [← specOver_comp m_u, ← specOver_comp l_u, ← specOver_comp r_u]
    simp only [Category.assoc, hu_thick_unit, hu1_m]
    rw [mul_comm (specOver l_u ≫ u₁), mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨δ₄, hδ₄, hd₄⟩ := exists_shrink_eq_one_of_restrict_eq_one G (hu2_sym hqsq0 hqsq1) d_err hd_unit
  let q_h : ℝ := max δ₄ q_sq; have hqh0 : 0 < q_h := lt_of_lt_of_le hδ₄.1 (le_max_left _ _); have hqh1 : q_h < 1 := max_lt hδ₄.2 hqsq1
  let r_half := symRadii 1 hqh0 hqh1; have hrh_le_sq : r_half ≤ r_sq := symRadii_le 1 hqsq0 hqsq1 hqh0 hqh1 (le_max_right _ _)
  have hrh_mul : r_half.mul r_half ≤ r₁ := (PolyannulusRadii.mul_le_mul hrh_le_sq hrh_le_sq).trans hr_sq_mul; have hrh_le : r_half ≤ r₁ := hrh_le_sq.trans hr_sq_le
  refine ⟨r₁, r_half, unit_le_symRadii 1 hq₁0 hq₁1, hrh_mul, hrh_le, ⟨hq₁1, (one_lt_inv₀ hq₁0).mpr hq₁1⟩, ⟨hqh1, (one_lt_inv₀ hqh0).mpr hqh1⟩, u_thick, hu_thick_unit, ?_⟩
  have h_one := hd₄ (r_half.append r_half) (hu2_sym hqh0 hqh1) (PolyannulusRadii.append_le_append hrh_le_sq hrh_le_sq) (hsym_δ hqh0 hqh1 hδ₄.1 (le_max_left _ _))
  obtain ⟨h1, h2, h3⟩ := restrict_comp_mul_inl_inr (K := K) (r₂ := r_sq) hrh_le_sq hr_sq_mul hr_sq_le le_rfl (PolyannulusRadii.append_le_append hrh_le_sq hrh_le_sq)
  simp only [Polyannulus.restrict_id, AlgHom.id_comp] at h1 h2 h3; simp only [d_err, specOver_comp_mul, specOver_comp_inv, ← Category.assoc, specOver_comp, h1, h2, h3] at h_one
  exact eq_of_mul_inv_eq_one (by rw [mul_inv_rev, mul_comm (_⁻¹), ← mul_assoc]; exact h_one)
end Extension1D

section ProdGDim
private lemma coordEmbed_weight_le' {g : ℕ} (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (z : ℤ) :
    polyannulusWeight r.ρ r.R (Pi.single i z) ≤ polyannulusWeight r₁.ρ r₁.R (fun _ ↦ z) := by
  rw [polyannulusWeight, Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim), Pi.single_eq_same, polyannulusWeight, Fin.prod_univ_one]
  by_cases hz : 0 ≤ z
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k := ⟨z.toNat, (Int.toNat_of_nonneg hz).symm⟩; rw [ite_eq_left hz, ite_eq_left hz, zpow_natCast, zpow_natCast]; exact pow_le_pow_left₀ ((r₁.pos 0).le.trans (hr.1.trans (r.le i))) hr.2 k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = -(k : ℤ) := ⟨(-z).toNat, by have := Int.toNat_of_nonneg (show 0 ≤ -z by omega); omega⟩; rw [ite_eq_right hz, ite_eq_right hz, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; exact inv_anti₀ (pow_pos (r₁.pos 0) k) (pow_le_pow_left₀ (r₁.pos 0).le hr.1 k)

private def pairExpHom {g : ℕ} (i : Fin g) : (Fin (1 + 1) → ℤ) →+ (Fin (g + g) → ℤ) where
  toFun p := Fin.append (Pi.single i (p (Fin.castAdd 1 0))) (Pi.single i (p (Fin.natAdd 1 0)))
  map_zero' := by simp [(append_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩]
  map_add' p q := by simpa [appendEquiv, Pi.single_add] using appendEquiv (g₁ := g) (g₂ := g) |>.map_add (Pi.single i (p (Fin.castAdd 1 0)), Pi.single i (p (Fin.natAdd 1 0))) (Pi.single i (q (Fin.castAdd 1 0)), Pi.single i (q (Fin.natAdd 1 0)))

private def coordEmbedPair {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) :
    Polyannulus K (1 + 1) (r₁.append r₁) →ₐ[K] Polyannulus K (g + g) (r.append r) :=
  Polyannulus.mapExp (pairExpHom i)
    (fun p q h ↦ by
      obtain ⟨h1, h2⟩ := append_eq_append_iff.mp h; obtain ⟨a, b, rfl⟩ := eq_append p; obtain ⟨c, d, rfl⟩ := eq_append q
      refine funext (Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_)) <;> fin_cases t
      · have h1' := congrFun h1 i; simp only [Pi.single_eq_same, Fin.append_left] at h1' ⊢; exact h1'
      · have h2' := congrFun h2 i; simp only [Pi.single_eq_same, Fin.append_right] at h2' ⊢; exact h2')
    fun p ↦ by
      obtain ⟨a, b, rfl⟩ := eq_append p; change polyannulusWeight (r.append r).ρ (r.append r).R (Fin.append (Pi.single i (Fin.append a b (Fin.castAdd 1 0))) (Pi.single i (Fin.append a b (Fin.natAdd 1 0)))) ≤ _
      rw [Fin.append_left, Fin.append_right, polyannulusWeight_append, polyannulusWeight_append]
      exact mul_le_mul (coordEmbed_weight_le' i r₁ r hr (a 0)) (coordEmbed_weight_le' i r₁ r hr (b 0)) (polyannulusWeight_pos r.pos r.le _).le (polyannulusWeight_pos r₁.pos r₁.le _).le

private lemma norm_coordEmbedPair_le {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (f : Polyannulus K (1 + 1) (r₁.append r₁)) :
    ‖coordEmbedPair i r₁ r hr f‖ ≤ ‖f‖ := Polyannulus.norm_mapExp_le _ _ _ f

theorem eval_coordEmbed_ext {K F : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F]
    {g : ℕ} (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0)
    (x : Fin g → Fˣ) (hx : ∀ j, r.ρ j ≤ ‖(x j).val‖ ∧ ‖(x j).val‖ ≤ r.R j) (f : Polyannulus K 1 r₁) :
    let hxi : ∀ j : Fin 1, r₁.ρ j ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r₁.R j := fun j ↦ by fin_cases j; exact ⟨hr.1.trans (hx i).1, (hx i).2.trans hr.2⟩
    Polyannulus.eval r x hx (Polyannulus.coordEmbed i r₁ r hr f) = Polyannulus.eval r₁ (fun _ ↦ x i) hxi f := by
  intro hxi; refine eq_of_bounded_linear_monomial' ((Polyannulus.eval r x hx).comp (Polyannulus.coordEmbed i r₁ r hr)).toLinearMap (Polyannulus.eval r₁ (fun _ ↦ x i) hxi).toLinearMap
    (fun h ↦ (Polyannulus.norm_eval_le r x hx _).trans (Polyannulus.norm_coordEmbed_le i r₁ r hr h)) (fun h ↦ Polyannulus.norm_eval_le r₁ _ hxi h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Polyannulus.coordEmbed_monomial, Polyannulus.eval_monomial, evalChar]; congr 1
  exact congrArg Units.val ((Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim)).trans (by simp))

private theorem eval_coordSlice_ext {K F : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F]
    {g : ℕ} (i : Fin g) (t : Fˣ) (ht : ‖(t : F)‖ = 1) (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    let ht₁ : ∀ j : Fin 1, (PolyannulusRadii.unit 1).ρ j ≤ ‖(t : F)‖ ∧ ‖(t : F)‖ ≤ (PolyannulusRadii.unit 1).R j := fun _ ↦ ⟨ht.ge, ht.le⟩
    let htg : ∀ j : Fin g, (PolyannulusRadii.unit g).ρ j ≤ ‖(Function.update (1 : Fin g → Fˣ) i t j : F)‖ ∧ ‖(Function.update (1 : Fin g → Fˣ) i t j : F)‖ ≤ (PolyannulusRadii.unit g).R j :=
      fun j ↦ by by_cases hj : j = i <;> simp [PolyannulusRadii.unit, hj, ht]
    Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ t) ht₁ (Polyannulus.coordSlice i f) = Polyannulus.eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Fˣ) i t) htg f := by
  intro ht₁ htg; refine eq_of_bounded_linear_monomial' ((Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ t) ht₁).comp (Polyannulus.coordSlice i)).toLinearMap
    (Polyannulus.eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Fˣ) i t) htg).toLinearMap
    (fun h ↦ (Polyannulus.norm_eval_le _ _ ht₁ _).trans (Polyannulus.norm_coordSlice_le i h)) (fun h ↦ Polyannulus.norm_eval_le _ _ htg h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Polyannulus.coordSlice_monomial, Polyannulus.eval_monomial, evalChar, Fin.prod_univ_one]
  exact congrArg (algebraMap K F c * ·) (congrArg Units.val ((Finset.prod_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim)).trans (by simp)).symm)

/-- **Assemble `g` 1D extensions into a `g`-dimensional thickened group homomorphism `u_g : T_{r_g}^g → A`**. -/
theorem prod_1D_extensions_to_gD {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A]
    (r_i r_half : Fin g → PolyannulusRadii 1) (hr_hmul : ∀ i, (r_half i).mul (r_half i) ≤ r_i i) (hr_hle : ∀ i, r_half i ≤ r_i i)
    (hr_strict : ∀ i, (r_half i).ρ 0 < 1 ∧ 1 < (r_half i).R 0) (u_i : ∀ i : Fin g, Over.mk (Spec.algebraMap K (Polyannulus K 1 (r_i i))) ⟶ A)
    (hu_hom : ∀ i, IsPolyannulusGroupHom (hr_hmul i) (hr_hle i) (u_i i))
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (hu_slice : ∀ i, specOver (Polyannulus.restrict (by intro j; fin_cases j; exact ⟨((hr_hle i 0).1).trans (hr_strict i).1.le, (hr_strict i).2.le.trans (hr_hle i 0).2⟩ : PolyannulusRadii.unit 1 ≤ r_i i)) ≫ u_i i = specOver (Polyannulus.coordSlice i) ≫ u_unit) :
    ∃ (r_g r_g_half : PolyannulusRadii g) (hr_gu : PolyannulusRadii.unit g ≤ r_g) (hr_gmul : r_g_half.mul r_g_half ≤ r_g) (hr_gle : r_g_half ≤ r_g),
      (∀ i, r_g.ρ i < 1 ∧ 1 < r_g.R i) ∧ (∀ i, r_g_half.ρ i < 1 ∧ 1 < r_g_half.R i) ∧
      ∃ (hr_emb : ∀ i, (r_i i).ρ 0 ≤ r_g.ρ i ∧ r_g.R i ≤ (r_i i).R 0) (u_g : Over.mk (Spec.algebraMap K (Polyannulus K g r_g)) ⟶ A),
        IsPolyannulusGroupHom hr_gmul hr_gle u_g ∧
        (∀ (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F] (x : Fin g → Fˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r_g.R i),
          specOver (Polyannulus.eval r_g x hx) ≫ u_g = ∏ i : Fin g, (specOver (Polyannulus.eval (r_i i) (fun _ ↦ x i) (fun j ↦ by fin_cases j; exact ⟨(hr_emb i).1.trans (hx i).1, (hx i).2.trans (hr_emb i).2⟩)) ≫ u_i i)) ∧
        (∀ (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K F],
          (∀ x : unitTorusSubgroup F g, specOver (Polyannulus.eval (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit =
              ∏ i : Fin g, (specOver (Polyannulus.eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Fˣ) i (x.1 i)) (fun j ↦ by by_cases hj : j = i <;> simp [PolyannulusRadii.unit, hj, x.2 i])) ≫ u_unit)) →
          ∀ x : unitTorusSubgroup F g, specOver (Polyannulus.eval r_g x.1 (fun i ↦ ⟨(hr_gu i).1.trans (x.2 i).ge, (x.2 i).le.trans (hr_gu i).2⟩)) ≫ u_g =
            specOver (Polyannulus.eval (PolyannulusRadii.unit g) x.1 (fun i ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)) ≫ u_unit) := by
  classical
  let S : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g ↦ max ((r_half j).ρ 0) (((r_half j).R 0)⁻¹))
  let q_h : ℝ := S.max' (Finset.insert_nonempty _ _); have hqh0 : 0 < q_h := lt_of_lt_of_le (by norm_num) (Finset.le_max' S _ (Finset.mem_insert_self _ _))
  have hqh1 : q_h < 1 := (Finset.max'_lt_iff S _).mpr fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by rw [h]; norm_num) fun hx' ↦ by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'; exact max_lt (hr_strict j).1 ((inv_lt_one₀ (zero_lt_one.trans (hr_strict j).2)).mpr (hr_strict j).2)
  let r_g_half := symRadii g hqh0 hqh1; let r_g := r_g_half.mul r_g_half; have hqh_inv : 1 < q_h⁻¹ := (one_lt_inv₀ hqh0).mpr hqh1
  have hr_g_strict (i : Fin g) : r_g.ρ i < 1 ∧ 1 < r_g.R i := ⟨by change q_h * q_h < 1; nlinarith, by change 1 < q_h⁻¹ * q_h⁻¹; nlinarith⟩
  have hr_gu : PolyannulusRadii.unit g ≤ r_g := PolyannulusRadii.unit_le_mul (unit_le_symRadii g hqh0 hqh1)
  have hr_gle : r_g_half ≤ r_g := fun _ ↦ ⟨by change q_h * q_h ≤ q_h; nlinarith, by change q_h⁻¹ ≤ q_h⁻¹ * q_h⁻¹; nlinarith⟩
  have hr_h_emb (i : Fin g) : (r_half i).ρ 0 ≤ r_g_half.ρ i ∧ r_g_half.R i ≤ (r_half i).R 0 := by
    have hle : max ((r_half i).ρ 0) (((r_half i).R 0)⁻¹) ≤ q_h := Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact ⟨(le_max_left _ _).trans hle, (inv_le_comm₀ (zero_lt_one.trans (hr_strict i).2) hqh0).mp ((le_max_right _ _).trans hle)⟩
  have hr_emb (i : Fin g) : (r_i i).ρ 0 ≤ r_g.ρ i ∧ r_g.R i ≤ (r_i i).R 0 :=
    ⟨(hr_hmul i 0).1.trans (mul_le_mul (hr_h_emb i).1 (hr_h_emb i).1 ((r_half i).pos 0).le hqh0.le),
     (mul_le_mul (hr_h_emb i).2 (hr_h_emb i).2 (inv_pos.mpr hqh0).le (zero_lt_one.trans (hr_strict i).2).le).trans (hr_hmul i 0).2⟩
  let u_g : Over.mk (Spec.algebraMap K (Polyannulus K g r_g)) ⟶ A := ∏ i : Fin g, (specOver (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i)) ≫ u_i i)
  refine ⟨r_g, r_g_half, hr_gu, le_rfl, hr_gle, hr_g_strict, fun _ ↦ ⟨hqh1, hqh_inv⟩, hr_emb, u_g, ?_, ?_, ?_⟩
  · simp only [IsPolyannulusGroupHom, u_g, specOver_comp_prod, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    let ep := coordEmbedPair (K := K) i (r_half i) r_g_half (hr_h_emb i)
    have hrm {d : ℕ} {ra rb : PolyannulusRadii d} (hle : ra ≤ rb) (m : Fin d → ℤ) (c : K) : Polyannulus.restrict hle (Polyannulus.monomial rb m c) = Polyannulus.monomial ra m c := rfl
    have hm : ((Polyannulus.mulPullback r_g_half).comp (Polyannulus.restrict (le_rfl : r_g_half.mul r_g_half ≤ r_g))).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i)) = ep.comp ((Polyannulus.mulPullback (r_half i)).comp (Polyannulus.restrict (hr_hmul i))) := by
      refine AlgHom.ext (eq_of_bounded_linear_monomial'
        (((Polyannulus.mulPullback r_g_half).comp (Polyannulus.restrict (le_rfl : r_g_half.mul r_g_half ≤ r_g))).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i))).toLinearMap
        (ep.comp ((Polyannulus.mulPullback (r_half i)).comp (Polyannulus.restrict (hr_hmul i)))).toLinearMap
        (fun f ↦ (Polyannulus.norm_mulPullback_le r_g_half _).trans ((Polyannulus.norm_restrict_le (le_rfl : r_g_half.mul r_g_half ≤ r_g) _).trans (Polyannulus.norm_coordEmbed_le i (r_i i) r_g (hr_emb i) f)))
        (fun f ↦ (norm_coordEmbedPair_le i (r_half i) r_g_half (hr_h_emb i) _).trans ((Polyannulus.norm_mulPullback_le (r_half i) _).trans (Polyannulus.norm_restrict_le (hr_hmul i) f)))
        fun m c ↦ ?_)
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Polyannulus.coordEmbed_monomial]
      change (Polyannulus.mulPullback r_g_half) (Polyannulus.monomial (r_g_half.mul r_g_half) (Pi.single i (m 0)) c) = _
      rw [Polyannulus.mulPullback_monomial, hrm]
      simp only [Polyannulus.mulPullback_monomial, ep, coordEmbedPair, Polyannulus.mapExp_monomial, pairExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.append_left, Fin.append_right]
    have hl : ((Polyannulus.inl r_g_half r_g_half).comp (Polyannulus.restrict hr_gle)).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i)) = ep.comp ((Polyannulus.inl (r_half i) (r_half i)).comp (Polyannulus.restrict (hr_hle i))) :=
      AlgHom.ext <| eq_of_bounded_linear_monomial' (((Polyannulus.inl r_g_half r_g_half).comp (Polyannulus.restrict hr_gle)).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i))).toLinearMap (ep.comp ((Polyannulus.inl (r_half i) (r_half i)).comp (Polyannulus.restrict (hr_hle i)))).toLinearMap
        (fun f ↦ (Polyannulus.norm_inl_le r_g_half r_g_half _).trans ((Polyannulus.norm_restrict_le hr_gle _).trans (Polyannulus.norm_coordEmbed_le i (r_i i) r_g (hr_emb i) f)))
        (fun f ↦ (norm_coordEmbedPair_le i (r_half i) r_g_half (hr_h_emb i) _).trans ((Polyannulus.norm_inl_le (r_half i) (r_half i) _).trans (Polyannulus.norm_restrict_le (hr_hle i) f)))
        fun m c ↦ by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Polyannulus.coordEmbed_monomial, hrm, Polyannulus.inl_monomial, ep, coordEmbedPair, Polyannulus.mapExp_monomial, pairExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.append_left, Fin.append_right, Pi.zero_apply, Pi.single_zero]
    have hr : ((Polyannulus.inr r_g_half r_g_half).comp (Polyannulus.restrict hr_gle)).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i)) = ep.comp ((Polyannulus.inr (r_half i) (r_half i)).comp (Polyannulus.restrict (hr_hle i))) :=
      AlgHom.ext <| eq_of_bounded_linear_monomial' (((Polyannulus.inr r_g_half r_g_half).comp (Polyannulus.restrict hr_gle)).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i))).toLinearMap (ep.comp ((Polyannulus.inr (r_half i) (r_half i)).comp (Polyannulus.restrict (hr_hle i)))).toLinearMap
        (fun f ↦ (Polyannulus.norm_inr_le r_g_half r_g_half _).trans ((Polyannulus.norm_restrict_le hr_gle _).trans (Polyannulus.norm_coordEmbed_le i (r_i i) r_g (hr_emb i) f)))
        (fun f ↦ (norm_coordEmbedPair_le i (r_half i) r_g_half (hr_h_emb i) _).trans ((Polyannulus.norm_inr_le (r_half i) (r_half i) _).trans (Polyannulus.norm_restrict_le (hr_hle i) f)))
        fun m c ↦ by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Polyannulus.coordEmbed_monomial, hrm, Polyannulus.inr_monomial, ep, coordEmbedPair, Polyannulus.mapExp_monomial, pairExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.append_left, Fin.append_right, Pi.zero_apply, Pi.single_zero]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, specOver_comp, specOver_comp, specOver_comp, hm, hl, hr]
    rw [← specOver_comp ep, ← specOver_comp ep, ← specOver_comp ep]
    simp only [Category.assoc, ← specOver_comp_mul]; congr 1; exact hu_hom i
  · intro F _ _ _ _ x hx; simp only [u_g, specOver_comp_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Category.assoc, specOver_comp]; congr 1; exact congrArg specOver (AlgHom.ext fun f ↦ eval_coordEmbed_ext i (r_i i) r_g (hr_emb i) x hx f)
  · intro F _ _ _ _ hprod x; rw [hprod x]; simp only [u_g, specOver_comp_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Category.assoc, specOver_comp]
    have h1 : (Polyannulus.eval (K := K) r_g x.1 (fun j ↦ ⟨(hr_gu j).1.trans (x.2 j).ge, (x.2 j).le.trans (hr_gu j).2⟩)).comp (Polyannulus.coordEmbed i (r_i i) r_g (hr_emb i)) =
        (Polyannulus.eval (K := K) (PolyannulusRadii.unit 1) (fun _ ↦ x.1 i) (fun _ ↦ ⟨(x.2 i).ge, (x.2 i).le⟩)).comp (Polyannulus.restrict (by intro j; fin_cases j; exact ⟨((hr_hle i 0).1).trans (hr_strict i).1.le, (hr_strict i).2.le.trans (hr_hle i 0).2⟩ : PolyannulusRadii.unit 1 ≤ r_i i)) :=
      AlgHom.ext fun f ↦ eval_coordEmbed_ext i (r_i i) r_g (hr_emb i) x.1 (fun j ↦ ⟨(hr_gu j).1.trans (x.2 j).ge, (x.2 j).le.trans (hr_gu j).2⟩) f
    rw [h1, ← specOver_comp, Category.assoc, hu_slice i, ← Category.assoc, specOver_comp]; congr 1; exact congrArg specOver (AlgHom.ext fun f ↦ eval_coordSlice_ext i (x.1 i) (x.2 i) f)
end ProdGDim
end Lib.AlgebraicGeometry.Degeneration
