module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.FiniteDim.FourierTail
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.FiniteDim.Sturm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Finite Siegel Cover and Explicit Sturm Trace Cutoffs for Principal Level `K(𝔪)`

Generalizes `Lib.HilbertModularForms.FiniteDim.Sturm` from `K₁(𝔫)` to principal congruence levels
`K(𝔪)`: cusp period lattice specification, finite Siegel cover (via compactness of `K₁(𝔪)` and
openness of `K(𝔪)`), fixed-weight and explicit `O(N log N)` vanishing trace bounds, and the
`O((B + 1)^g)` dual-lattice counting bound.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type*} [Field F] [NumberField F]

/-- The principal congruence level `K(𝔪) ≤ GL₂(𝔸ᶠ)`. -/
abbrev KPrincipal (𝔪 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
  principalLevel F (Fin 2) 𝔪.1

/-- The principal ideal `(m)` of `𝓞 F` as a nonzero integral ideal for `m ≠ 0`. -/
def natIdeal (F : Type*) [Field F] [NumberField F] {m : ℕ} (hm : m ≠ 0) : (Ideal (𝓞 F))⁰ :=
  ⟨Ideal.span {(m : 𝓞 F)}, mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦ by
    have hbot : Ideal.span {(m : 𝓞 F)} = ⊥ := by simpa [Ideal.zero_eq_bot] using h
    have hm0 : (m : 𝓞 F) = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl)
    exact hm (Nat.cast_eq_zero.mp hm0)⟩

/-- Chosen nonzero integral ideal `M` with `h⁻¹ K(M) h ≤ K(𝔪)` giving the horizontal period lattice
at `h ∈ GL₂(𝔸ᶠ)`. -/
def cuspPeriodIdealPrincipal (𝔪 : (Ideal (𝓞 F))⁰) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  FractionalIdeal.mk0 F <| Classical.epsilon fun M : (Ideal (𝓞 F))⁰ ↦
    (principalLevel F (Fin 2) M.1).map (MulAut.conj h⁻¹).toMonoidHom ≤ KPrincipal 𝔪

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-! ### Main theorems -/

/-- Specification of the horizontal period lattice `cuspPeriodIdealPrincipal 𝔪 h`. -/
theorem cuspPeriodIdealPrincipal_spec (𝔪 : (Ideal (𝓞 F))⁰) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∃ M : (Ideal (𝓞 F))⁰,
      cuspPeriodIdealPrincipal 𝔪 h = FractionalIdeal.mk0 F M ∧
      (principalLevel F (Fin 2) M.1).map (MulAut.conj h⁻¹).toMonoidHom ≤ KPrincipal 𝔪 := by
  let _ := ‹NumberField.IsTotallyReal F›
  have h𝔪 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  have hex : ∃ M : (Ideal (𝓞 F))⁰,
      (principalLevel F (Fin 2) M.1).map (MulAut.conj h⁻¹).toMonoidHom ≤ KPrincipal 𝔪 := by
    obtain ⟨M, hM0, hle⟩ := exists_map_conj_principalLevel_le F h h𝔪
    exact ⟨⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩, hle⟩
  exact ⟨_, rfl, Classical.epsilon_spec hex⟩

private theorem isPeriodic_at_cusp_principal {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (KPrincipal 𝔪)) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsPeriodic (cuspPeriodIdealPrincipal 𝔪 h) (fun z ↦ f z h) := by
  obtain ⟨M, hM_eq, hM_conj⟩ := cuspPeriodIdealPrincipal_spec 𝔪 h
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  intro β hβ z; rw [hM_eq, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ; obtain ⟨r, hrM, rfl⟩ := hβ
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F r)
  have hγ_pos : γ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show (γ.det : F) = 1 by simp [γ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
    exact NumberField.isTotallyPositive_one
  have hγ_mem : diagEmb γ ∈ principalLevel F (Fin 2) M.1 := by
    have heq : diagEmb γ = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [γ, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr hrM
  have hu : h⁻¹ * diagEmb γ * h ∈ KPrincipal 𝔪 := hM_conj ⟨diagEmb γ, hγ_mem, rfl⟩
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ_pos h) z
  rw [slash_upperRightHom] at haut
  have hinv := mem_invariantSubmodule_iff.mp hf.1.1.2 _ hu (addReal (algebraMap (𝓞 F) F r) z) h
  rwa [show diagEmb γ * h = h * (h⁻¹ * diagEmb γ * h) by group, hinv] at haut

/-- Finite Siegel cover for the principal congruence level `K(𝔪)` (via `exists_finite_siegel_cover`,
`isCompact_level1`, and `isOpen_principalLevel`). -/
theorem exists_finite_siegel_cover_principal (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ (y₀ : ℝ) (H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])), 0 < y₀ ∧
      ∀ (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
        ∃ γ ∈ GL2Plus F, ∃ h ∈ H, ∃ u ∈ KPrincipal 𝔪,
          diagEmb γ * g = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im := by
  classical
  obtain ⟨y₀, H₁, hy₀, hcov₁⟩ := exists_finite_siegel_cover P 𝔪
  have h𝔪 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let U : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
    fun s ↦ (fun x ↦ s⁻¹ * x) ⁻¹' (KPrincipal 𝔪 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
  obtain ⟨S, hS⟩ := (isCompact_level1 F 𝔪.1).elim_finite_subcover U
    (fun s ↦ (isOpen_principalLevel F (Fin 2) h𝔪).preimage (continuous_const_mul s⁻¹))
    (fun k _ ↦ Set.mem_iUnion.mpr ⟨k, by simp [U]⟩)
  refine ⟨y₀, H₁.biUnion (fun h₁ ↦ S.image (fun s ↦ h₁ * s)), hy₀, fun z g ↦ ?_⟩
  obtain ⟨γ, hγ, h₁, hh₁, u₁, hu₁, hgu, hy⟩ := hcov₁ z g; obtain ⟨s, hs, hus⟩ := Set.mem_iUnion₂.mp (hS hu₁)
  refine ⟨γ, hγ, h₁ * s, Finset.mem_biUnion.mpr ⟨h₁, hh₁, Finset.mem_image_of_mem _ hs⟩, s⁻¹ * u₁, hus, ?_, hy⟩
  rw [hgu, ← mul_assoc, mul_assoc h₁ s s⁻¹, mul_inv_cancel, mul_one]

private theorem exists_global_weightedNorm_bound_principal {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {y₀ : ℝ} (hy₀ : 0 < y₀) {H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hcov : ∀ (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      ∃ γ ∈ GL2Plus F, ∃ h ∈ H, ∃ u ∈ KPrincipal 𝔪,
        diagEmb γ * g = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (KPrincipal 𝔪))
    (h0 : k ≤ 0 ∨ ∀ h ∈ H, fourierCoeff (cuspPeriodIdealPrincipal 𝔪 h) (fun z ↦ f z h) 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z g, weightedNorm k f z g ≤ M := by
  classical
  choose M hM0 hM using fun h : H ↦ exists_weightedNorm_bound_on_siegel (hf.1.2 h.1)
    (isPeriodic_at_cusp_principal hf h.1) (hf.2 h.1) (h0.imp id fun hzero ↦ hzero h.1 h.2) hy₀
  refine ⟨∑ h : H, M h, Finset.sum_nonneg fun h _ ↦ hM0 h, fun z g ↦ ?_⟩
  obtain ⟨γ, hγ, h, hh, u, hu, hgu, hy⟩ := hcov z g
  rw [← weightedNorm_smul_eq hf hγ (inv_mem hu) z g, show diagEmb γ * g * u⁻¹ = h by rw [hgu, mul_inv_cancel_right]]
  exact (hM ⟨h, hh⟩ (γ • z) hy).trans (Finset.single_le_sum (f := M) (fun x _ ↦ hM0 x) (Finset.mem_univ (⟨h, hh⟩ : H)))

private theorem eq_zero_of_weight_neg_principal (P : PolarizationData F) {k : ℤ} (hk : k < 0)
    {𝔪 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (KPrincipal 𝔪)) : f = 0 := by
  obtain ⟨y₀, _, hy₀, hcov⟩ := exists_finite_siegel_cover_principal P 𝔪
  obtain ⟨M, hM0, hM⟩ := exists_global_weightedNorm_bound_principal hy₀ hcov hf (Or.inl hk.le)
  ext z g; let I := cuspPeriodIdealPrincipal 𝔪 g; let φ : HilbertHalfSpace F → ℂ := fun w ↦ f w g
  have hhol : IsHolomorphic φ := hf.1.2 g; have hper : IsPeriodic I φ := isPeriodic_at_cusp_principal hf g
  have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := hf.2 g
  have hMφ : ∀ w, (∏ v : InfinitePlace F, (w v).im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M := fun w ↦ hM w g
  let d : ℝ := Fintype.card (InfinitePlace F); let p : ℝ := -d * (k : ℝ) / 2
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < p := by have : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk; dsimp only [p]; nlinarith
  have hs0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsp : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n + 1)) ^ p) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hs0
  have hzero0 : fourierCoeff I φ 0 = 0 := norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa [p, d, neg_mul] using hsp.const_mul M) (Eventually.of_forall fun n : ℕ ↦
      norm_fourierCoeff_zero_le_of_weightedNorm_le hhol hper hM0 hMφ (s := (1 : ℝ) / (n + 1)) (by positivity))
  have hzerop : ∀ b, NumberField.IsTotallyPositive b → fourierCoeff I φ b = 0 := fun b hb ↦ by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (2 * Real.pi * d * ((1 : ℝ) / (n + 1)))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (hs0.const_mul (2 * Real.pi * d))
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa [p, d, neg_mul] using (hsp.const_mul _).mul hexp)
      (Eventually.of_forall fun n : ℕ ↦ norm_fourierCoeff_le_of_weightedNorm_le hhol hper hM0 hMφ hb (s := (1 : ℝ) / (n + 1)) (by positivity))
  have hall : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}, fourierCoeff I φ b.1 * eF b.1 z = 0 := fun b ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp [h0]
    · rcases fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd h0 with hb0 | hb
      · rw [hb0] at h0; exact absurd hzero0 h0
      · exact absurd (hzerop b.1 hb) h0
  simpa [φ, hall] using (hasSum_fourier_of_isBigO hhol hper hbdd z).tsum_eq.symm

open Classical in
private lemma summable_tail_dual (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Summable fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      if NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1 then
        Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1) else 0 :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs with h1 h2 <;> [exact le_rfl; exact absurd h1.1 h2; positivity; exact le_rfl])
    (summable_exp_neg_trace_dual I hc)

open Classical in
private theorem eq_zero_of_vanishing_of_tail_le {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {y₀ : ℝ} (hy₀ : 0 < y₀)
    {H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hcov : ∀ (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), ∃ γ ∈ GL2Plus F, ∃ h ∈ H,
      ∃ u ∈ KPrincipal 𝔪, diagEmb γ * g = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im)
    (hk0 : 0 ≤ (k : ℝ)) {D : ℝ} (hD : 0 < D)
    (hD_bd : ∀ t : ℝ, 0 < t → t ^ ((Fintype.card (InfinitePlace F) : ℝ) * (k : ℝ) / 2) * Real.exp (-Real.pi * t) ≤ D)
    {B : ℝ} (hB0 : 0 ≤ B)
    (htail : ∀ h ∈ H, (∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (cuspPeriodIdealPrincipal 𝔪 h : FractionalIdeal (𝓞 F)⁰ F)},
        if NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1 then
          Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) else 0) ≤
        1 / (2 * (Real.exp (2 * Real.pi * Fintype.card (InfinitePlace F)) * D)))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (KPrincipal 𝔪))
    (hvan : ∀ h ∈ H, ∀ b ∈ FractionalIdeal.dual ℤ ℚ (cuspPeriodIdealPrincipal 𝔪 h : FractionalIdeal (𝓞 F)⁰ F),
      (b = 0 ∨ NumberField.IsTotallyPositive b) → ∑ w : InfinitePlace F, realEmb w b ≤ B →
      fourierCoeff (cuspPeriodIdealPrincipal 𝔪 h) (fun z ↦ f z h) b = 0) : f = 0 := by
  let d : ℝ := Fintype.card (InfinitePlace F); let C₀ : ℝ := Real.exp (2 * Real.pi * d) * D
  have hC₀ : 0 < C₀ := mul_pos (Real.exp_pos _) hD; have hc₀ : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
  obtain ⟨M, _, hM⟩ := exists_global_weightedNorm_bound_principal hy₀ hcov hf
    (Or.inr fun h hh ↦ hvan h hh 0 (Submodule.zero_mem _) (Or.inl rfl) (by simpa using hB0))
  let S : Set ℝ := Set.range fun p : HilbertHalfSpace F × GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ weightedNorm k f p.1 p.2
  have hS_ne : S.Nonempty := ⟨_, ⟨(fun _ ↦ UpperHalfPlane.I, 1), rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨M, fun _ ⟨p, hp⟩ ↦ hp ▸ hM p.1 p.2⟩; let M₀ : ℝ := sSup S
  have hM₀_nn : 0 ≤ M₀ := (weightedNorm_nonneg k f (fun _ ↦ UpperHalfPlane.I) 1).trans (le_csSup hS_bdd ⟨(fun _ ↦ UpperHalfPlane.I, 1), rfl⟩)
  have hM₀_le : ∀ z g, weightedNorm k f z g ≤ M₀ := fun z g ↦ le_csSup hS_bdd ⟨(z, g), rfl⟩
  have h_half : ∀ z g, weightedNorm k f z g ≤ (1 / 2) * M₀ := fun z g ↦ by
    obtain ⟨γ, hγ, h, hh, u, hu, hgu, hy⟩ := hcov z g
    rw [← weightedNorm_smul_eq hf hγ (inv_mem hu) z g, show diagEmb γ * g * u⁻¹ = h by rw [hgu, mul_inv_cancel_right]]
    set z' := γ • z; let I := cuspPeriodIdealPrincipal 𝔪 h; let φ : HilbertHalfSpace F → ℂ := fun w ↦ f w h
    have hhol := hf.1.2 h; have hper := isPeriodic_at_cusp_principal hf h; have hbdd := hf.2 h
    let P_im : ℝ := (∏ w : InfinitePlace F, (z' w).im) ^ ((k : ℝ) / 2); have hP_im_pos : 0 < P_im := Real.rpow_pos_of_pos (prod_im_pos z') _
    let tail : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} → ℝ :=
      fun b ↦ if NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1
        then Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) else 0
    have hbd : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
        ‖fourierCoeff I φ b.1 * eF b.1 z'‖ ≤ (M₀ * C₀ / P_im) * tail b := fun b ↦ by
      by_cases hcond : NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1
      · have hfc := norm_fourierCoeff_le_of_weightedNorm_le hhol hper hM₀_nn (fun w ↦ hM₀_le w h) hcond.1 (s := 1) zero_lt_one
        have heF_norm : ‖eF b.1 z'‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * (z' w).im) := by
          simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Finset.mul_sum]
        let t : InfinitePlace F → ℝ := fun w ↦ realEmb w b.1 * (z' w).im
        have ht_pos : ∀ w, 0 < t w := fun w ↦ mul_pos (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)) (z' w).im_pos
        let T : ℝ := ∑ w : InfinitePlace F, t w; have hT_pos : 0 < T := Finset.sum_pos (fun w _ ↦ ht_pos w) Finset.univ_nonempty
        have hprod_le : (∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * P_im ≤ T ^ (d * (k : ℝ) / 2) := by
          have h1 : ∏ w : InfinitePlace F, t w ≤ T ^ Fintype.card (InfinitePlace F) := by
            rw [← Finset.card_univ, ← Finset.prod_const (s := Finset.univ) (b := T)]
            exact Finset.prod_le_prod₀ (fun w _ ↦ (ht_pos w).le) fun w _ ↦ Finset.single_le_sum (fun v _ ↦ (ht_pos v).le) (Finset.mem_univ w)
          have hbn : 0 ≤ ∏ w : InfinitePlace F, realEmb w b.1 := Finset.prod_nonneg fun w _ ↦ (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)).le
          rw [show (∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * P_im = (∏ w : InfinitePlace F, t w) ^ ((k : ℝ) / 2) by
            dsimp only [P_im, t]; rw [← Real.mul_rpow hbn (prod_im_pos z').le, ← Finset.prod_mul_distrib]]
          exact (Real.rpow_le_rpow (Finset.prod_nonneg fun w _ ↦ (ht_pos w).le) h1 (by positivity)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, mul_div_assoc])
        have hexp_le : Real.exp (-Real.pi * T) ≤ Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) := Real.exp_le_exp.mpr <| by
          have : Real.pi * y₀ * ∑ w : InfinitePlace F, realEmb w b.1 ≤ Real.pi * T := by
            rw [mul_assoc, Finset.mul_sum]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) Real.pi_pos.le
            rw [mul_comm y₀]; exact mul_le_mul_of_nonneg_left (hy w) (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)).le
          linarith
        have hmul_le : P_im * ‖fourierCoeff I φ b.1 * eF b.1 z'‖ ≤ M₀ * C₀ * Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) := by
          rw [norm_mul, heF_norm]
          have hstep1 : P_im * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * T)) ≤
              M₀ * Real.exp (2 * Real.pi * d) * T ^ (d * (k : ℝ) / 2) * (Real.exp (-Real.pi * T) * Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1)) :=
            calc P_im * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * T))
                ≤ P_im * (M₀ * (∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * (1 : ℝ) ^ (-d * (k : ℝ) / 2) * Real.exp (2 * Real.pi * d * 1) * Real.exp (-2 * Real.pi * T)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfc (Real.exp_nonneg _)) hP_im_pos.le
              _ = M₀ * Real.exp (2 * Real.pi * d) * ((∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * P_im) * (Real.exp (-Real.pi * T) * Real.exp (-Real.pi * T)) := by
                  simp only [Real.one_rpow, mul_one, show Real.exp (-2 * Real.pi * T) = Real.exp (-Real.pi * T) * Real.exp (-Real.pi * T) by rw [← Real.exp_add]; ring_nf]; ring
              _ ≤ _ := by gcongr
          calc P_im * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * T))
              ≤ M₀ * (Real.exp (2 * Real.pi * d) * (T ^ (d * (k : ℝ) / 2) * Real.exp (-Real.pi * T))) * Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) := hstep1.trans_eq (by ring)
            _ ≤ _ := by dsimp only [C₀]; gcongr; exact hD_bd T hT_pos
        dsimp only [tail]; simp only [hcond]; rw [div_mul_eq_mul_div, le_div_iff₀ hP_im_pos, mul_comm _ P_im]; exact hmul_le
      · have hfc0 : fourierCoeff I φ b.1 = 0 := by
          by_contra hne; have hsupp := fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd hne
          by_cases hle : ∑ w : InfinitePlace F, realEmb w b.1 ≤ B
          · exact hne (hvan h hh b.1 b.2 hsupp hle)
          · rcases hsupp with h0 | htp
            · exact hle (by simpa [h0] using hB0)
            · exact hcond ⟨htp, not_le.mp hle⟩
        simp only [hfc0, zero_mul, norm_zero]; exact mul_nonneg (div_nonneg (mul_nonneg hM₀_nn hC₀.le) hP_im_pos.le) (by dsimp [tail]; split_ifs; positivity)
    calc weightedNorm k f z' h = P_im * ‖φ z'‖ := rfl
      _ ≤ P_im * ((M₀ * C₀ / P_im) * ∑' b, tail b) := mul_le_mul_of_nonneg_left
          ((hasSum_fourier_of_isBigO hhol hper hbdd z').norm_le_of_bounded ((summable_tail_dual I hc₀ B).hasSum.mul_left (M₀ * C₀ / P_im)) hbd) hP_im_pos.le
      _ ≤ P_im * ((M₀ * C₀ / P_im) * (1 / (2 * C₀))) := by gcongr; exact htail h hh
      _ = (1 / 2) * M₀ := by field_simp [hP_im_pos.ne', hC₀.ne']
  have hM₀_zero : M₀ = 0 := by linarith [csSup_le hS_ne (by rintro _ ⟨⟨z, g⟩, rfl⟩; exact h_half z g)]
  ext z g; exact (weightedNorm_eq_zero_iff k f z g).mp (le_antisymm ((hM₀_le z g).trans_eq hM₀_zero) (weightedNorm_nonneg k f z g))

/-- Fixed-weight Sturm vanishing trace cutoff for `M_k(K(𝔪))` (arbitrary weight `k : ℤ`). -/
theorem exists_vanishing_trace_bound_principal (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ (H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (B : ℝ), 0 ≤ B ∧
      ∀ f ∈ ModularForms k (KPrincipal 𝔪),
        (∀ h ∈ H, ∀ b ∈ FractionalIdeal.dual ℤ ℚ (cuspPeriodIdealPrincipal 𝔪 h : FractionalIdeal (𝓞 F)⁰ F),
          (b = 0 ∨ NumberField.IsTotallyPositive b) → ∑ w : InfinitePlace F, realEmb w b ≤ B →
          fourierCoeff (cuspPeriodIdealPrincipal 𝔪 h) (fun z ↦ f z h) b = 0) → f = 0 := by
  classical
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover_principal P 𝔪
  by_cases hk : k < 0; · exact ⟨H, 0, le_rfl, fun f hf _ ↦ eq_zero_of_weight_neg_principal P hk hf⟩
  have hk0 : 0 ≤ (k : ℝ) := Int.cast_nonneg_iff.mpr (not_lt.mp hk); let d : ℝ := Fintype.card (InfinitePlace F)
  obtain ⟨D, hD, hD_bd⟩ := exists_rpow_mul_exp_bound (by positivity : 0 ≤ d * (k : ℝ) / 2) Real.pi_pos
  have hc₀ : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
  choose Bh hBh0 hBh_tail using fun h : H ↦
    exists_trace_bound_tail_le (cuspPeriodIdealPrincipal 𝔪 h.1) hc₀ (by positivity : 0 < 1 / (2 * (Real.exp (2 * Real.pi * d) * D)))
  let B : ℝ := ∑ h : H, Bh h; have hB0 : 0 ≤ B := Finset.sum_nonneg fun h _ ↦ hBh0 h
  refine ⟨H, B, hB0, fun f hf hvan ↦ eq_zero_of_vanishing_of_tail_le hy₀ hcov hk0 hD hD_bd hB0 (fun h hh ↦ ?_) hf hvan⟩
  have hBhB : Bh ⟨h, hh⟩ ≤ B := Finset.single_le_sum (fun x _ ↦ hBh0 x) (Finset.mem_univ (⟨h, hh⟩ : H))
  refine (Summable.tsum_le_tsum (fun b ↦ ?_) (summable_tail_dual _ hc₀ B) (summable_tail_dual _ hc₀ (Bh ⟨h, hh⟩))).trans (hBh_tail ⟨h, hh⟩)
  split_ifs with h1 h2 <;> [exact le_rfl; exact absurd ⟨h1.1, hBhB.trans_lt h1.2⟩ h2; positivity; exact le_rfl]

/-- Explicit `O(N log N)` Sturm vanishing trace cutoff for `M_N(K(𝔪))` uniform in `N ≥ 2`. -/
theorem exists_vanishing_trace_bound_principal_explicit (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ (H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (C₁ : ℝ), 0 < C₁ ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ f ∈ ModularForms (N : ℤ) (KPrincipal 𝔪),
        (∀ h ∈ H, ∀ b ∈ FractionalIdeal.dual ℤ ℚ (cuspPeriodIdealPrincipal 𝔪 h : FractionalIdeal (𝓞 F)⁰ F),
          (b = 0 ∨ NumberField.IsTotallyPositive b) → ∑ w : InfinitePlace F, realEmb w b ≤ C₁ * (N : ℝ) * Real.log N →
          fourierCoeff (cuspPeriodIdealPrincipal 𝔪 h) (fun z ↦ f z h) b = 0) → f = 0 := by
  classical
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover_principal P 𝔪
  let d : ℝ := Fintype.card (InfinitePlace F)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos; have hd1 : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hc₀2 : 0 < Real.pi * y₀ / 2 := by positivity
  let Sh (h : H) : ℝ := ∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (cuspPeriodIdealPrincipal 𝔪 h.1 : FractionalIdeal (𝓞 F)⁰ F)},
    if NumberField.IsTotallyPositive b.1 then Real.exp (-(Real.pi * y₀ / 2) * ∑ w : InfinitePlace F, realEmb w b.1) else 0
  have hSh_nn : ∀ h, 0 ≤ Sh h := fun h ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  let S₀ : ℝ := 1 + ∑ h : H, Sh h; have hS₀1 : 1 ≤ S₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun h _ ↦ hSh_nn h)
  let A : ℝ := 2 * Real.exp (2 * Real.pi * d) * S₀; have hA2 : 2 ≤ A := by have : 1 ≤ Real.exp (2 * Real.pi * d) := Real.one_le_exp (by positivity); nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K₁ : ℝ := Real.log A / (2 * Real.log 2) + d * Real.log d / (2 * Real.log 2) + d / 2 + 1
  have hK₁ : 0 < K₁ := by have := (Real.log_pos (by linarith : 1 < A)).le; have := Real.log_nonneg hd1; positivity
  let C₁ : ℝ := (2 / (Real.pi * y₀)) * K₁
  refine ⟨H, C₁, by positivity, fun N hN f hf hvan ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log zero_lt_two hN2
  let B : ℝ := C₁ * (N : ℝ) * Real.log N; have hB0 : 0 ≤ B := by positivity
  let a : ℝ := d * (N : ℝ) / 2; have ha : 0 < a := by positivity
  let D : ℝ := (d * (N : ℝ)) ^ a; have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hD_bd : ∀ t : ℝ, 0 < t → t ^ a * Real.exp (-Real.pi * t) ≤ D := fun t ht ↦ by
    let x : ℝ := Real.pi * t / a; have hx : 0 < x := by positivity
    have hxp : x ^ a ≤ Real.exp (Real.pi * t) := (Real.rpow_le_rpow hx.le (show x ≤ Real.exp x by linarith [Real.add_one_le_exp x]) ha.le).trans_eq
      (by rw [← Real.exp_mul]; dsimp [x]; rw [div_mul_cancel₀ _ ha.ne'])
    have ht_eq : t ^ a = (a / Real.pi) ^ a * x ^ a := by rw [← Real.mul_rpow (by positivity) hx.le]; congr 1; dsimp [x]; field_simp [Real.pi_pos.ne', ha.ne']
    have ha_le : a / Real.pi ≤ d * (N : ℝ) := (div_le_div_of_nonneg_left ha.le zero_lt_one (by linarith [Real.two_le_pi])).trans (by dsimp [a]; linarith [show 0 ≤ d * (N : ℝ) by positivity])
    calc t ^ a * Real.exp (-Real.pi * t) = (a / Real.pi) ^ a * (x ^ a * Real.exp (-Real.pi * t)) := by rw [ht_eq]; ring
      _ ≤ (a / Real.pi) ^ a * (Real.exp (Real.pi * t) * Real.exp (-Real.pi * t)) := by gcongr
      _ = (a / Real.pi) ^ a := by rw [← Real.exp_add]; ring_nf; simp
      _ ≤ D := Real.rpow_le_rpow (by positivity) ha_le ha.le
  let C₀ : ℝ := Real.exp (2 * Real.pi * d) * D; have hC₀ : 0 < C₀ := mul_pos (Real.exp_pos _) hD
  have hexp_bd : 2 * C₀ * S₀ ≤ Real.exp ((Real.pi * y₀ / 2) * B) := (Real.exp_log (by positivity)).symm.trans_le <| Real.exp_le_exp.mpr <| by
    have h1_le : 1 ≤ (N : ℝ) * Real.log N / (2 * Real.log 2) := by rw [one_le_div (by positivity)]; nlinarith
    have hA_le : Real.log A ≤ (Real.log A / (2 * Real.log 2)) * ((N : ℝ) * Real.log N) :=
      (mul_one _).symm.trans_le ((mul_le_mul_of_nonneg_left h1_le (Real.log_pos (by linarith)).le).trans_eq (by ring))
    have hd_le : a * Real.log d ≤ (d * Real.log d / (2 * Real.log 2)) * ((N : ℝ) * Real.log N) := by
      calc a * Real.log d = a * (Real.log d * 1) := by ring
        _ ≤ a * (Real.log d * (Real.log N / Real.log 2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlogN) (Real.log_nonneg hd1)) ha.le
        _ = _ := by dsimp [a]; ring
    have haN_le : a * Real.log N = (d / 2) * ((N : ℝ) * Real.log N) := by dsimp [a]; ring
    have hK_eq : (Real.pi * y₀ / 2) * B = K₁ * ((N : ℝ) * Real.log N) := by dsimp [B, C₁]; field_simp [Real.pi_pos.ne', hy₀.ne']
    rw [show 2 * C₀ * S₀ = A * (d * (N : ℝ)) ^ a by dsimp [C₀, A, D]; ring,
      Real.log_mul (by linarith) hD.ne', Real.log_rpow (by positivity), Real.log_mul hd.ne' (by positivity), mul_add, hK_eq]
    dsimp [K₁]; nlinarith [show 0 ≤ (N : ℝ) * Real.log N by positivity]
  refine eq_zero_of_vanishing_of_tail_le hy₀ hcov (by positivity) hD (by simpa [a] using hD_bd) hB0 (fun h hh ↦ ?_) hf hvan
  have htail_le : (∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (cuspPeriodIdealPrincipal 𝔪 h : FractionalIdeal (𝓞 F)⁰ F)},
      if NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1 then
        Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) else 0) ≤ Real.exp (-(Real.pi * y₀ / 2) * B) * Sh ⟨h, hh⟩ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun b ↦ ?_) (summable_tail_dual _ (mul_pos Real.pi_pos hy₀) B) ((summable_exp_neg_trace_dual _ hc₀2).mul_left _)
    by_cases hcond : NumberField.IsTotallyPositive b.1 ∧ B < ∑ w : InfinitePlace F, realEmb w b.1
    · simp only [hcond, and_self, ite_true, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := hcond.2; nlinarith [Real.pi_pos, hy₀])
    · simp only [hcond, ite_false]; positivity
  have hSh_le : Sh ⟨h, hh⟩ ≤ S₀ := (Finset.single_le_sum (fun x _ ↦ hSh_nn x) (Finset.mem_univ (⟨h, hh⟩ : H))).trans (by linarith)
  have hdiv : Real.exp (-(Real.pi * y₀ / 2) * B) * S₀ ≤ 1 / (2 * C₀) := by
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one_div, le_div_iff₀ (by positivity)]; linarith [hexp_bd]
  exact htail_le.trans ((mul_le_mul_of_nonneg_left hSh_le (Real.exp_pos _).le).trans hdiv)

/-- Lattice-point counting bound: `#{b ∈ I^∨ : (b = 0 ∨ b ≫ 0) ∧ Tr(b) ≤ B} ≤ C₂ (B + 1)^g`. -/
theorem card_dual_pos_trace_le_bound (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ B : ℝ, 0 ≤ B →
      ((finite_dual_pos_trace_le I B).toFinset.card : ℝ) ≤
        C₂ * (B + 1) ^ Fintype.card (InfinitePlace F) := by
  classical
  let e := basisOfFractionalIdeal F I; let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKb : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) → ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w : InfinitePlace F, realEmb w b.1 := fun b hb ↦ by
    have hnn (w) : 0 ≤ realEmb w b.1 := hb.elim (fun h ↦ by simp [h]) fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
    have htr (j) : ((dualEquiv I b j : ℤ) : ℝ) = ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
      exact_mod_cast (show ((dualEquiv I b j : ℤ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
        rw [← Rat.cast_intCast, dualEquiv_apply I b j, trace_eq_sum_realEmb, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
    calc ∑ j, |(dualEquiv I b j : ℝ)| = ∑ j, |∑ w, realEmb w b.1 * realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ by rw [htr]
      _ ≤ ∑ j, ∑ w, realEmb w b.1 * |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)]
      _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w b.1 := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ K * ∑ w, realEmb w b.1 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right ((Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)
  let g : ℕ := Fintype.card (InfinitePlace F); let C₁ : ℝ := max (2 * K) 3
  refine ⟨C₁ ^ g, pow_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) g, fun B hB ↦ ?_⟩
  let N : ℤ := ⌈K * B⌉; let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let box : Finset (ι → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-N) N
  let f : F → (ι → ℤ) := fun b ↦ if hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then dualEquiv I ⟨b, hb⟩ else 0
  have hf_mem : ∀ b ∈ (finite_dual_pos_trace_le I B).toFinset, f b ∈ box := fun b hb ↦ by
    rw [Set.Finite.mem_toFinset] at hb; simp only [f, hb.1, ↓reduceDIte, box, Fintype.mem_piFinset, Finset.mem_Icc]; intro j
    exact_mod_cast abs_le.mp (((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ((hKb ⟨b, hb.1⟩ hb.2.1).trans (mul_le_mul_of_nonneg_left hb.2.2 hK.le))).trans (Int.le_ceil _))
  have hf_inj : Set.InjOn f ((finite_dual_pos_trace_le I B).toFinset : Set F) := fun b₁ hb₁ b₂ hb₂ heq ↦ by
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hb₁ hb₂; simp only [f, hb₁.1, hb₂.1, ↓reduceDIte] at heq
    exact congrArg Subtype.val ((dualEquiv I).injective heq)
  have hcard : ((finite_dual_pos_trace_le I B).toFinset.card : ℝ) ≤ (box.card : ℝ) := by exact_mod_cast Finset.card_le_card_of_injOn f hf_mem hf_inj
  have hbox_card : (box.card : ℝ) = ((Finset.Icc (-N) N).card : ℝ) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow]; rw [card_chooseBasis_eq_card_infinitePlace I]
  have hIcc_card : ((Finset.Icc (-N) N).card : ℝ) ≤ C₁ * (B + 1) := by
    have h1 : ((Finset.Icc (-N) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by have := Int.ceil_nonneg (mul_nonneg hK.le hB); omega)]; push_cast; ring
    have h2 : (N : ℝ) < K * B + 1 := show (⌈K * B⌉ : ℝ) < K * B + 1 from Int.ceil_lt_add_one (K * B)
    have hC_K : 2 * K ≤ C₁ := le_max_left _ _; have hC_3 : 3 ≤ C₁ := le_max_right _ _; nlinarith
  exact hcard.trans (hbox_card.trans_le ((pow_le_pow_left₀ (Nat.cast_nonneg _) hIcc_card g).trans_eq (mul_pow _ _ _)))

end TotallyReal

end Lib.HilbertModularForms.Geometry.Compactification
