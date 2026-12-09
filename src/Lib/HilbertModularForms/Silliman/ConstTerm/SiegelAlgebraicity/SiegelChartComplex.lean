module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PrimitiveConductor
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicRel
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.MultivarLiouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Complex Uniformization Chart Data and Zero-Locus Hypersurface (`SiegelChartComplex`)

1. `isHolomorphic_eq_zero_of_eventuallyEq_zero`: identity theorem on `ℍ^F`.
2. `SiegelChartComplexData`: complex analytic uniformization data on an integral domain
   `ℂ`-algebra `B_ℂ` with Noether normalization `ι_poly : ℂ[X₁..X_g] ↪ B_ℂ`.
3. `SiegelChartComplexData.exists_nonvanish_of_poly`: nonvanishing of nonzero polynomials on
   `{Δ ≠ 0 ∧ E ≠ 0}`.
4. `SiegelChartComplexData.exists_zeroLocus_poly`: any nonzero modular form `E_k` vanishes on
   `{Δ ≠ 0}` only over a proper algebraic hypersurface `G_E = 0`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Metric Module NumberField Polynomial UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section SiegelChartComplex

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Identity theorem on `ℍ^F`: a holomorphic function vanishing on a neighborhood of a point is `0`. -/
lemma isHolomorphic_eq_zero_of_eventuallyEq_zero {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ) {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ x in 𝓝 (fun w ↦ (τ₀ w : ℂ)), φ (fun w ↦ UpperHalfPlane.ofComplex (x w)) = 0) :
    φ = 0 := funext fun τ₁ ↦ by
  let p₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  let p₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
  let γ : ℂ → InfinitePlace F → ℂ := fun t w ↦ (1 - t) * p₀ w + t * p₁ w
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun w ↦
      ((differentiable_const (1 : ℂ)).sub differentiable_id).mul_const (p₀ w) |>.add
        (differentiable_id.mul_const (p₁ w))
  let U : Set ℂ := γ ⁻¹' halfSpaceSet F
  have hU_open : IsOpen U := isOpen_halfSpaceSet.preimage hγ_diff.continuous
  let seg : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1
  have hseg_sub : seg ⊆ U := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ w
    have him : (γ (t : ℂ) w).im = (1 - t) * (τ₀ w).im + t * (τ₁ w).im := by
      simp [γ, p₀, p₁, Complex.add_im, Complex.mul_im]
    rw [him]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using (τ₀ w).im_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (τ₀ w).im_pos.le)
        (mul_pos ht_pos (τ₁ w).im_pos)
  let W : Set ℂ := connectedComponentIn U 0
  have hW_open : IsOpen W := hU_open.connectedComponentIn
  have hseg_W : seg ⊆ W :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
  let g : ℂ → ℂ := fun t ↦ φ (fun w ↦ UpperHalfPlane.ofComplex (γ t w))
  have hg_an : AnalyticOnNhd ℂ g W :=
    (hhol.comp hγ_diff.differentiableOn fun _ ht ↦ connectedComponentIn_subset U 0 ht).analyticOnNhd hW_open
  have hγ0 : γ 0 = p₀ := funext fun w ↦ by simp [γ]
  have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := (hγ_diff.continuous.continuousAt.tendsto.mono_right
    (by rw [hγ0])).eventually hev
  have h0W : (0 : ℂ) ∈ W := hseg_W ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h1W : (1 : ℂ) ∈ W := hseg_W ⟨(1 : ℝ), ⟨zero_le_one, le_rfl⟩, by simp⟩
  have h1 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_connectedComponentIn h0W hg_ev h1W
  have hγ1 : (fun w ↦ UpperHalfPlane.ofComplex (γ 1 w)) = τ₁ := funext fun w ↦ by
    simp [γ, p₁, UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ w).im_pos]
  simpa only [g, hγ1, Pi.zero_apply] using h1

/-- Complex analytic chart data on an integral domain `ℂ`-algebra `B_ℂ` uniformized by `Γ \ ℍ^F`. -/
structure SiegelChartComplexData (Γ : Subgroup (GL (Fin 2) F))
    (B_ℂ : Type*) [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ] where
  hΓ_pos : Γ ≤ GL2Plus F
  M_cong : (Ideal (𝓞 F))⁰
  hcong_le : ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
    diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ Γ
  w₀ : ℕ
  hw₀ : 0 < w₀
  Δ : HilbertHalfSpace F → ℂ
  hΔ : ClassicalModularForm Γ (w₀ : ℤ) Δ
  N : Fin (Module.finrank ℚ F) → HilbertHalfSpace F → ℂ
  hN : ∀ i, ClassicalModularForm Γ (w₀ : ℤ) (N i)
  ι_poly : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ →ₐ[ℂ] B_ℂ
  hι_inj : Function.Injective ι_poly
  hfin_poly : letI : Algebra (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ :=
    ι_poly.toRingHom.toAlgebra; Module.Finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ
  η : HilbertHalfSpace F → (B_ℂ →ₐ[ℂ] ℂ)
  hη_hol : ∀ b : B_ℂ, DifferentiableOn ℂ
    (fun x : InfinitePlace F → ℂ ↦ η (fun v ↦ UpperHalfPlane.ofComplex (x v)) b)
    {x ∈ halfSpaceSet F | Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ≠ 0}
  hη_coord : ∀ z : HilbertHalfSpace F, Δ z ≠ 0 →
    ∀ i, η z (ι_poly (MvPolynomial.X i)) = N i z / Δ z
  G₀ : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ
  hG₀_ne : G₀ ≠ 0
  hsection : ∀ (t : Fin (Module.finrank ℚ F) → ℂ), MvPolynomial.eval t G₀ ≠ 0 →
    ∀ p : B_ℂ →ₐ[ℂ] ℂ, (∀ Q, p (ι_poly Q) = MvPolynomial.eval t Q) →
      ∃ (ε : ℝ) (s : (Fin (Module.finrank ℚ F) → ℂ) → (InfinitePlace F → ℂ)),
        0 < ε ∧ DifferentiableOn ℂ s (ball t ε) ∧
        (∀ w ∈ ball t ε, s w ∈ halfSpaceSet F) ∧
        (∀ w ∈ ball t ε, Δ (fun v ↦ UpperHalfPlane.ofComplex (s w v)) ≠ 0) ∧
        (∀ w ∈ ball t ε, ∀ i, N i (fun v ↦ UpperHalfPlane.ofComplex (s w v)) /
          Δ (fun v ↦ UpperHalfPlane.ofComplex (s w v)) = w i) ∧
        η (fun v ↦ UpperHalfPlane.ofComplex (s t v)) = p
  hsep : ∀ z₁ z₂ : HilbertHalfSpace F, Δ z₁ ≠ 0 → Δ z₂ ≠ 0 →
    MvPolynomial.eval (fun i ↦ N i z₁ / Δ z₁) G₀ ≠ 0 → η z₁ = η z₂ →
    ∃ γ ∈ Γ, γ • z₁ = z₂

variable {Γ : Subgroup (GL (Fin 2) F)} {B_ℂ : Type*} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]

lemma SiegelChartComplexData.eval_ι_poly (S : SiegelChartComplexData (F := F) Γ B_ℂ)
    {z : HilbertHalfSpace F} (hΔz : S.Δ z ≠ 0)
    (Q : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) :
    S.η z (S.ι_poly Q) = MvPolynomial.eval (fun i ↦ S.N i z / S.Δ z) Q := by
  have h : (S.η z).comp S.ι_poly = MvPolynomial.aeval (fun i ↦ S.N i z / S.Δ z) := by
    apply MvPolynomial.algHom_ext; intro i
    simpa [MvPolynomial.aeval_X] using S.hη_coord z hΔz i
  exact AlgHom.congr_fun h Q

/-- Every nonzero `Q ∈ ℂ[X₁..X_g]` is nonvanishing on `{Δ ≠ 0 ∧ E ≠ 0}` for any nonzero holomorphic `E`. -/
lemma SiegelChartComplexData.exists_nonvanish_of_poly
    (S : SiegelChartComplexData (F := F) Γ B_ℂ) (P : PrimitiveConductorData S.ι_poly)
    {E : HilbertHalfSpace F → ℂ} (hE_hol : IsHolomorphic E) (hE_ne : E ≠ 0)
    {Q : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ} (hQ : Q ≠ 0) :
    ∃ z : HilbertHalfSpace F, S.Δ z ≠ 0 ∧ E z ≠ 0 ∧
      MvPolynomial.eval (fun i ↦ S.N i z / S.Δ z) Q ≠ 0 := by
  have hprod_ne : S.G₀ * P.c_cond * Q ≠ 0 := mul_ne_zero (mul_ne_zero S.hG₀_ne P.hc_cond_ne) hQ
  obtain ⟨t, ht⟩ := (dense_mvPolynomial_eval_ne_zero _ hprod_ne).nonempty
  have hG₀t : MvPolynomial.eval t S.G₀ ≠ 0 := fun h ↦ ht (by simp [h])
  have hct : MvPolynomial.eval t P.c_cond ≠ 0 := fun h ↦ ht (by simp [h])
  have hQt : MvPolynomial.eval t Q ≠ 0 := fun h ↦ ht (by simp [h])
  have hμ_deg : 0 < (P.μ.map (MvPolynomial.eval t)).natDegree := by
    have := P.hd_pos; rw [P.hμ_monic.natDegree_map]; omega
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root (P.μ.map (MvPolynomial.eval t))
    (by rw [Polynomial.degree_eq_natDegree (P.hμ_monic.map _).ne_zero]; exact_mod_cast hμ_deg.ne')
  let p := P.pointOverRoot t hct hlam
  obtain ⟨ε, s, hε, _, hs_half, hs_Δ, hs_coord, _⟩ :=
    S.hsection t hG₀t p (P.pointOverRoot_ι t hct hlam)
  let τ₀ : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (s t v)
  have hτ₀_coe : (fun v ↦ (τ₀ v : ℂ)) = s t := funext fun v ↦ by
    simp [τ₀, UpperHalfPlane.ofComplex_apply_of_im_pos (hs_half t (mem_ball_self hε) v)]
  have hcont_Δ : ContinuousAt (fun x : InfinitePlace F → ℂ ↦
      S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (s t) :=
    S.hΔ.1.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds (hs_half t (mem_ball_self hε)))
  have hcont_Q : ContinuousAt (fun x : InfinitePlace F → ℂ ↦
      MvPolynomial.eval (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
        S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) Q) (s t) := by
    have hcont_N (i) : ContinuousAt (fun x : InfinitePlace F → ℂ ↦
        S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v))) (s t) :=
      (S.hN i).1.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds (hs_half t (mem_ball_self hε)))
    have hcont_rat : ContinuousAt (fun x : InfinitePlace F → ℂ ↦ fun i ↦
        S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) / S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (s t) :=
      continuousAt_pi.mpr fun i ↦ (hcont_N i).div hcont_Δ (hs_Δ t (mem_ball_self hε))
    exact (MvPolynomial.continuous_eval Q).continuousAt.comp hcont_rat
  have hev_good : ∀ᶠ x in 𝓝 (s t), x ∈ halfSpaceSet F ∧
      S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ≠ 0 ∧
      MvPolynomial.eval (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
        S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) Q ≠ 0 := by
    have hhalf_ev : ∀ᶠ x in 𝓝 (s t), x ∈ halfSpaceSet F :=
      isOpen_halfSpaceSet.mem_nhds (hs_half t (mem_ball_self hε))
    refine hhalf_ev.and
      ((hcont_Δ.eventually_ne (hs_Δ t (mem_ball_self hε))).and
        (hcont_Q.eventually_ne (by
          have := hs_coord t (mem_ball_self hε)
          simpa only [this] using hQt)))
  by_contra hnot; push Not at hnot
  have hE_ev0 : ∀ᶠ x in 𝓝 (fun v ↦ (τ₀ v : ℂ)),
      E (fun v ↦ UpperHalfPlane.ofComplex (x v)) = 0 := by
    rw [hτ₀_coe]
    refine hev_good.mono fun x ⟨_, hΔx, hQx⟩ ↦ ?_
    by_contra hEx; exact hQx (hnot _ hΔx hEx)
  exact hE_ne (isHolomorphic_eq_zero_of_eventuallyEq_zero hE_hol hE_ev0)

/-- Any nonzero modular form `E_k` vanishes on `{Δ ≠ 0}` only over a proper hypersurface `G_E = 0`. -/
lemma SiegelChartComplexData.exists_zeroLocus_poly
    (S : SiegelChartComplexData (F := F) Γ B_ℂ) (P : PrimitiveConductorData S.ι_poly)
    {k : ℕ} {E_k : HilbertHalfSpace F → ℂ} (hEk : ClassicalModularForm Γ (k : ℤ) E_k)
    (hEk_ne : E_k ≠ 0) :
    ∃ G_E : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ, G_E ≠ 0 ∧
      ∀ z : HilbertHalfSpace F, S.Δ z ≠ 0 →
        MvPolynomial.eval (fun i ↦ S.N i z / S.Δ z) G_E ≠ 0 → E_k z ≠ 0 := by
  let g := Module.finrank ℚ F
  have hEk_pow : ClassicalModularForm Γ ((k * S.w₀ : ℕ) : ℤ) (fun z ↦ E_k z ^ S.w₀) := by
    have h := classicalModularForm_pow hEk S.w₀
    have hk : (S.w₀ : ℤ) * (k : ℤ) = ((k * S.w₀ : ℕ) : ℤ) := by push_cast; ring
    rwa [hk] at h
  have hΔ_pow : ClassicalModularForm Γ ((k * S.w₀ : ℕ) : ℤ) (fun z ↦ S.Δ z ^ k) := by
    have h := classicalModularForm_pow S.hΔ k
    have hk : (k : ℤ) * (S.w₀ : ℤ) = ((k * S.w₀ : ℕ) : ℤ) := by push_cast; ring
    rwa [hk] at h
  have hΔ_ne : S.Δ ≠ 0 := fun h0 ↦ by
    obtain ⟨t, ht⟩ := (dense_mvPolynomial_eval_ne_zero _ (mul_ne_zero S.hG₀_ne P.hc_cond_ne)).nonempty
    have hG₀t : MvPolynomial.eval t S.G₀ ≠ 0 := fun h ↦ ht (by simp [h])
    have hct : MvPolynomial.eval t P.c_cond ≠ 0 := fun h ↦ ht (by simp [h])
    have hμ_deg : 0 < (P.μ.map (MvPolynomial.eval t)).natDegree := by
      have := P.hd_pos; rw [P.hμ_monic.natDegree_map]; omega
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root (P.μ.map (MvPolynomial.eval t))
      (by rw [Polynomial.degree_eq_natDegree (P.hμ_monic.map _).ne_zero]; exact_mod_cast hμ_deg.ne')
    obtain ⟨ε, s, hε, _, _, hs_Δ, _, _⟩ := S.hsection t hG₀t (P.pointOverRoot t hct hlam)
      (P.pointOverRoot_ι t hct hlam)
    exact hs_Δ t (mem_ball_self hε) (by simp [h0])
  have hnonempty : ∀ Q : MvPolynomial (Fin g) ℂ, Q ≠ 0 →
      ∃ z : HilbertHalfSpace F, S.Δ z ≠ 0 ∧ S.Δ z ^ k ≠ 0 ∧
        MvPolynomial.eval (fun i ↦ S.N i z / S.Δ z) Q ≠ 0 := fun Q hQ ↦ by
    obtain ⟨z, hΔz, _, hQz⟩ := S.exists_nonvanish_of_poly P S.hΔ.1 hΔ_ne hQ
    exact ⟨z, hΔz, pow_ne_zero k hΔz, hQz⟩
  obtain ⟨d_deg, R, _, hR_top, hrel⟩ :=
    exists_poly_relation_of_classicalModularForms S.hΓ_pos S.M_cong S.hcong_le S.hΔ S.hN
      hEk_pow hΔ_pow hnonempty
  let S_nz : Finset (Fin (d_deg + 1)) := Finset.univ.filter fun j ↦ R j ≠ 0
  have hS_ne : S_nz.Nonempty := ⟨Fin.last d_deg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_top⟩⟩
  let j_min : Fin (d_deg + 1) := S_nz.min' hS_ne
  have hj_min_ne : R j_min ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S_nz hS_ne)).2
  have hlt_zero (j : Fin (d_deg + 1)) (hlt : j.1 < j_min.1) : R j = 0 := by
    by_contra hne
    have hle := Finset.min'_le S_nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    exact Nat.not_lt_of_ge hle hlt
  refine ⟨R j_min, hj_min_ne, fun z hΔz hRz hEz0 ↦ hRz ?_⟩
  let Φ : HilbertHalfSpace F → ℂ := fun τ ↦
    ∑ j : Fin (d_deg + 1), if j_min.1 ≤ j.1 then
      MvPolynomial.eval (fun i ↦ S.N i τ / S.Δ τ) (R j) *
        (E_k τ ^ S.w₀ / S.Δ τ ^ k) ^ (j.1 - j_min.1) else 0
  have hΦ_zero_of_ne (τ : HilbertHalfSpace F) (hΔτ : S.Δ τ ≠ 0) (hEτ : E_k τ ≠ 0) : Φ τ = 0 := by
    have hfac_ne : (E_k τ ^ S.w₀ / S.Δ τ ^ k) ^ j_min.1 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hEτ) (pow_ne_zero _ hΔτ))
    apply mul_right_cancel₀ hfac_ne
    rw [zero_mul]
    trans ∑ j : Fin (d_deg + 1), MvPolynomial.eval (fun i ↦ S.N i τ / S.Δ τ) (R j) *
        (E_k τ ^ S.w₀ / S.Δ τ ^ k) ^ j.1
    · dsimp only [Φ]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hle
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      · rw [zero_mul, hlt_zero j (by omega), map_zero, zero_mul]
    · exact hrel τ hΔτ (pow_ne_zero k hΔτ)
  have hcont_Φ : ContinuousAt (fun x : InfinitePlace F → ℂ ↦
      Φ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (fun v ↦ (z v : ℂ)) := by
    have hopen := isOpen_halfSpaceSet.mem_nhds (fun v ↦ (z v).im_pos)
    have hΔc := S.hΔ.1.continuousOn.continuousAt hopen
    have hEc := hEk.1.continuousOn.continuousAt hopen
    have hΔz' : S.Δ (fun v ↦ UpperHalfPlane.ofComplex (z v : ℂ)) ≠ 0 := by
      simpa only [UpperHalfPlane.ofComplex_apply] using hΔz
    have hrat_c : ContinuousAt (fun x : InfinitePlace F → ℂ ↦ fun i ↦
        S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
          S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (fun v ↦ (z v : ℂ)) :=
      continuousAt_pi.mpr fun i ↦
        ((S.hN i).1.continuousOn.continuousAt hopen).div hΔc hΔz'
    have hterm (j : Fin (d_deg + 1)) : ContinuousAt (fun x : InfinitePlace F → ℂ ↦
        if j_min.1 ≤ j.1 then
          MvPolynomial.eval (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
            S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (R j) *
            (E_k (fun v ↦ UpperHalfPlane.ofComplex (x v)) ^ S.w₀ /
              S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ^ k) ^ (j.1 - j_min.1) else 0)
        (fun v ↦ (z v : ℂ)) := by
      split_ifs
      · exact ((MvPolynomial.continuous_eval (R j)).continuousAt.comp hrat_c).mul
          (((hEc.pow S.w₀).div (hΔc.pow k) (pow_ne_zero k hΔz')).pow _)
      · exact continuousAt_const
    have hsum_c : ∀ s : Finset (Fin (d_deg + 1)), ContinuousAt (fun x : InfinitePlace F → ℂ ↦
        ∑ j ∈ s, if j_min.1 ≤ j.1 then
          MvPolynomial.eval (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
            S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (R j) *
            (E_k (fun v ↦ UpperHalfPlane.ofComplex (x v)) ^ S.w₀ /
              S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v)) ^ k) ^ (j.1 - j_min.1) else 0)
        (fun v ↦ (z v : ℂ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
    exact hsum_c Finset.univ
  have hΦ_z : Φ z = 0 := by
    by_contra hne
    have hopen := isOpen_halfSpaceSet.mem_nhds (fun v ↦ (z v).im_pos)
    have hΔc := S.hΔ.1.continuousOn.continuousAt hopen
    have hΔz' : S.Δ (fun v ↦ UpperHalfPlane.ofComplex (z v : ℂ)) ≠ 0 := by
      simpa only [UpperHalfPlane.ofComplex_apply] using hΔz
    have hΦz' : Φ (fun v ↦ UpperHalfPlane.ofComplex (z v : ℂ)) ≠ 0 := by
      simpa only [UpperHalfPlane.ofComplex_apply] using hne
    have hE0 : ∀ᶠ x in 𝓝 (fun v ↦ (z v : ℂ)), E_k (fun v ↦ UpperHalfPlane.ofComplex (x v)) = 0 :=
      (hΔc.eventually_ne hΔz').and (hcont_Φ.eventually_ne hΦz') |>.mono fun x ⟨hΔx, hΦx⟩ ↦ by
        by_contra hEx; exact hΦx (hΦ_zero_of_ne _ hΔx hEx)
    exact hEk_ne (isHolomorphic_eq_zero_of_eventuallyEq_zero hEk.1 hE0)
  have hΦ_eval : Φ z = MvPolynomial.eval (fun i ↦ S.N i z / S.Δ z) (R j_min) := by
    dsimp only [Φ]
    rw [Finset.sum_eq_single j_min]
    · simp
    · intro j _ hne
      split_ifs with hle
      · have hpos : 0 < j.1 - j_min.1 := by
          have : j.1 ≠ j_min.1 := fun h ↦ hne (Fin.ext h); omega
        rw [hEz0, zero_pow S.hw₀.ne', zero_div, zero_pow hpos.ne', mul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ j_min) h
  rw [← hΦ_eval]; exact hΦ_z

end SiegelChartComplex

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
