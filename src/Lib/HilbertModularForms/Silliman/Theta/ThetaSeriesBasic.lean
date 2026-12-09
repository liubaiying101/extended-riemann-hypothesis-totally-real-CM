module

public import Lib.HilbertModularForms.Silliman.Theta.AdelicTestFn
public import Lib.HilbertModularForms.Silliman.Theta.ThetaLattice
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adelic Hilbert `E_8` theta series: convergence, holomorphy, and `∞`-limit

Defines `thetaAdelic Φ z = ∑' x : Fin 8 → F, eF (Q_E8 x) z * Φ (algebraMap ∘ x)` and proves
summability, linearity in `Φ ∈ TestFn F 8`, holomorphy (`IsHolomorphic`), and
`Tendsto (thetaAdelic Φ) atImInfty (𝓝 (Φ 0))`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.NumberField.mixedEmbedding
open scoped Classical Matrix nonZeroDivisors NumberField SchwartzMap Topology

namespace Lib.HilbertModularForms.Silliman.Theta

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The adelic `E_8` theta series `Θ_Φ(z) = ∑_{x ∈ F^8} e_F(Q_E8 x z) Φ(x)`. -/
def thetaAdelic (Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) (z : HilbertHalfSpace F) : ℂ :=
  ∑' x : Fin 8 → F, eF (Q_E8 x) z * Φ (fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i))

/-- Shorthand for the diagonal embedding `F^8 → (𝔸ᶠ)^8`. -/
abbrev diag8 (x : Fin 8 → F) : Fin 8 → 𝔸ᶠ[𝓞 F, F] :=
  fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (x i)

omit [NumberField.IsTotallyReal F] in
theorem diag8_add (x y : Fin 8 → F) : diag8 (x + y) = diag8 x + diag8 y := by
  ext i; simp [diag8, map_add]

theorem toE8_injective : Function.Injective (toE8 (F := F)) := by
  intro x y h
  have hs : sigma8 x = sigma8 y := AE8_CLE.injective h
  ext i
  have w₀ : InfinitePlace F := Classical.arbitrary _
  exact (realEmb w₀).injective (congrArg (fun u : E8Real F ↦ u (w₀, i)) hs)

/-! ### Uniform Gaussian summability on `latE8` -/

/-- Equivalence between `Fin 8 → I` and `latE8 I`. -/
def equivLatE8 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) ≃ latE8 I where
  toFun y := ⟨toE8 (fun i ↦ (y i : F)), (mem_latE8_iff I _).mpr ⟨_, fun i ↦ (y i).2, rfl⟩⟩
  invFun ℓ :=
    let x := Classical.choose ((mem_latE8_iff I ℓ.1).mp ℓ.2)
    fun i ↦ ⟨x i, (Classical.choose_spec ((mem_latE8_iff I ℓ.1).mp ℓ.2)).1 i⟩
  left_inv y := by
    funext i
    apply Subtype.ext
    have hspec := Classical.choose_spec
      ((mem_latE8_iff I (toE8 (fun i ↦ (y i : F)))).mp
        ((mem_latE8_iff I _).mpr ⟨_, fun i ↦ (y i).2, rfl⟩))
    exact congrFun (toE8_injective hspec.2) i
  right_inv ℓ := by
    apply Subtype.ext
    exact (Classical.choose_spec ((mem_latE8_iff I ℓ.1).mp ℓ.2)).2

theorem equivLatE8_apply (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ((equivLatE8 I y : latE8 I) : E8Real F) = toE8 (fun i ↦ (y i : F)) := rfl

theorem summable_exp_latE8 (x₀ : Fin 8 → F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {δ : ℝ} (hδ : 0 < δ) :
    Summable fun y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F) ↦
      Real.exp (-Real.pi * δ * ‖toE8 (x₀ + fun i ↦ (y i : F))‖ ^ 2) := by
  have hb : 0 < ((Real.pi * δ : ℝ) : ℂ).re := by simp [Real.pi_pos, hδ]
  let g : 𝓢(E8Real F, ℂ) := SchwartzMap.gaussian hb
  have hsum := ZLattice.summable_norm_poisson_left (latE8 I) g (toE8 x₀)
  have hsum' := (equivLatE8 I).summable_iff.mpr hsum
  refine hsum'.congr fun y ↦ ?_
  simp only [Function.comp_apply, equivLatE8_apply, ← toE8_add, g, SchwartzMap.norm_gaussian_apply,
    Complex.ofReal_re]
  ring_nf

theorem norm_eF_Q_E8_le {x : Fin 8 → F} {z : HilbertHalfSpace F} {δ : ℝ}
    (hz : ∀ w : InfinitePlace F, δ ≤ (z w).im) :
    ‖eF (Q_E8 x) z‖ ≤ Real.exp (-Real.pi * δ * ‖toE8 x‖ ^ 2) := by
  rw [norm_eF_Q_E8, Real.exp_le_exp]
  have hnorm : ‖toE8 x‖ ^ 2 = ∑ w : InfinitePlace F, ∑ j : Fin 8, (toE8 x (w, j)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  rw [hnorm, neg_mul, show -Real.pi * δ * ∑ w, ∑ j, (toE8 x).ofLp (w, j) ^ 2 =
      -(Real.pi * (δ * ∑ w, ∑ j, (toE8 x).ofLp (w, j) ^ 2)) from by ring, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hz w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [NumberField.IsTotallyReal F] in
theorem boxIndicator_diag8_eq_ite (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ x : Fin 8 → F) :
    boxIndicator I x₀ (diag8 x) =
      if ∀ i : Fin 8, x i - x₀ i ∈ (I : FractionalIdeal (𝓞 F)⁰ F) then 1 else 0 := by
  simp only [boxIndicator, Set.indicator_apply, SetLike.mem_coe, Pi.one_apply, diag8, ← map_sub,
    algebraMap_mem_finiteAdelicIdeal_iff]
  by_cases h : ∀ i : Fin 8, x i - x₀ i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    exact Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (h i) hn
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun hp ↦ absurd hp hi)

theorem summable_thetaAdelic_box (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : Fin 8 → F)
    (z : HilbertHalfSpace F) :
    Summable fun x : Fin 8 → F ↦ eF (Q_E8 x) z * boxIndicator I x₀ (diag8 x) := by
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ (z w).im
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ (z w).im_pos
  have hz : ∀ w : InfinitePlace F, δ ≤ (z w).im := fun w ↦
    Finset.inf'_le (fun w ↦ (z w).im) (Finset.mem_univ w)
  rw [← (Equiv.addLeft x₀).summable_iff]
  have hterm (y : Fin 8 → F) :
      eF (Q_E8 (x₀ + y)) z * boxIndicator I x₀ (diag8 (x₀ + y)) =
        Set.indicator {u : Fin 8 → F | ∀ i, u i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}
          (fun u ↦ eF (Q_E8 (x₀ + u)) z) y := by
    rw [boxIndicator_diag8_eq_ite]
    have hi (i : Fin 8) : (x₀ + y) i - x₀ i = y i := add_sub_cancel_left (x₀ i) (y i)
    simp_rw [hi]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  dsimp only [Function.comp_def]
  simp_rw [Equiv.coe_addLeft, hterm]
  rw [← summable_subtype_iff_indicator]
  let e : (Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) ≃
      {u : Fin 8 → F | ∀ i, u i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨fun y ↦ ⟨fun i ↦ (y i : F), fun i ↦ (y i).2⟩, fun u i ↦ ⟨u.1 i, u.2 i⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.summable_iff]
  refine Summable.of_norm_bounded (summable_exp_latE8 x₀ I hδ) fun y ↦ ?_
  exact norm_eF_Q_E8_le hz

theorem thetaAdelic_box_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : Fin 8 → F)
    (z : HilbertHalfSpace F) :
    thetaAdelic (boxIndicator I x₀) z =
      ∑' y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F),
        eF (Q_E8 (x₀ + fun i ↦ (y i : F))) z := by
  rw [thetaAdelic, ← (Equiv.addLeft x₀).tsum_eq]
  have hterm (y : Fin 8 → F) :
      eF (Q_E8 (x₀ + y)) z * boxIndicator I x₀ (diag8 (x₀ + y)) =
        Set.indicator {u : Fin 8 → F | ∀ i, u i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}
          (fun u ↦ eF (Q_E8 (x₀ + u)) z) y := by
    rw [boxIndicator_diag8_eq_ite]
    have hi (i : Fin 8) : (x₀ + y) i - x₀ i = y i := add_sub_cancel_left (x₀ i) (y i)
    simp_rw [hi]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  simp_rw [Equiv.coe_addLeft, hterm]
  rw [← tsum_subtype]
  let e : (Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) ≃
      {u : Fin 8 → F | ∀ i, u i ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨fun y ↦ ⟨fun i ↦ (y i : F), fun i ↦ (y i).2⟩, fun u i ↦ ⟨u.1 i, u.2 i⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (e.tsum_eq fun u ↦ eF (Q_E8 (x₀ + u.1)) z).symm

theorem summable_thetaAdelic {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8)
    (z : HilbertHalfSpace F) :
    Summable fun x : Fin 8 → F ↦ eF (Q_E8 x) z * Φ (diag8 x) := by
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΦ
  have hfn : (fun x : Fin 8 → F ↦ eF (Q_E8 x) z * Φ (diag8 x)) =
      fun x ↦ ∑ b ∈ s, c b * (eF (Q_E8 x) z * boxIndicator I b (diag8 x)) := by
    ext x; rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hfn]
  exact summable_sum fun b _ ↦ (summable_thetaAdelic_box I b z).mul_left (c b)

theorem thetaAdelic_add {Φ₁ Φ₂ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (h₁ : Φ₁ ∈ TestFn F 8) (h₂ : Φ₂ ∈ TestFn F 8) :
    thetaAdelic (Φ₁ + Φ₂) = thetaAdelic Φ₁ + thetaAdelic Φ₂ := by
  ext z
  simp only [thetaAdelic, Pi.add_apply, mul_add]
  exact (summable_thetaAdelic h₁ z).tsum_add (summable_thetaAdelic h₂ z)

theorem thetaAdelic_smul (c : ℂ) {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} :
    thetaAdelic (c • Φ) = c • thetaAdelic Φ := by
  ext z
  simp only [thetaAdelic, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact tsum_mul_left

theorem thetaAdelic_zero : thetaAdelic (0 : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) = 0 := by
  ext z; simp [thetaAdelic]

theorem thetaAdelic_sum {κ : Type*} (s : Finset κ) (f : κ → (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ)
    (hf : ∀ i ∈ s, f i ∈ TestFn F 8) :
    thetaAdelic (∑ i ∈ s, f i) = ∑ i ∈ s, thetaAdelic (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [thetaAdelic_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, thetaAdelic_add
        (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Holomorphy and `atImInfty` limit -/

private lemma isHolomorphic_thetaAdelic_box (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x₀ : Fin 8 → F) :
    IsHolomorphic (thetaAdelic (boxIndicator I x₀)) := by
  intro z₀ hz₀
  let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun w ↦ (z₀ w).im) / 2
  have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hz₀ w)
  let U : Set (InfinitePlace F → ℂ) := Set.pi Set.univ fun _ ↦ {z : ℂ | δ < z.im}
  have hU_open : IsOpen U :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_lt continuous_const Complex.continuous_im
  have hz₀U : z₀ ∈ U := fun w _ ↦ by
    change δ < (z₀ w).im
    have hw : 2 * δ ≤ (z₀ w).im := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact Finset.inf'_le (fun v ↦ (z₀ v).im) (Finset.mem_univ w)
    linarith
  have hU_sub : U ⊆ halfSpaceSet F := fun z hz w ↦ hδ.trans (hz w (Set.mem_univ w))
  let f (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : InfinitePlace F → ℂ) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w (Q_E8 (x₀ + fun i ↦ (y i : F))) : ℂ) * z w)
  let L (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) : (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
    ∑ w : InfinitePlace F,
      ((2 * (Real.pi : ℂ) * Complex.I *
        (realEmb w (Q_E8 (x₀ + fun i ↦ (y i : F))) : ℂ)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w)
  let df (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : InfinitePlace F → ℂ) :
      (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
    f y z • L y
  have hf_hasFDeriv (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : InfinitePlace F → ℂ) :
      HasFDerivAt (f y) (df y z) z := by
    let lin : (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
      ∑ w : InfinitePlace F, (realEmb w (Q_E8 (x₀ + fun i ↦ (y i : F))) : ℂ) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w
    have hL : L y = (2 * (Real.pi : ℂ) * Complex.I) • lin := by
      simp only [L, lin, Finset.smul_sum, smul_smul]
    have hlin : (fun z ↦ 2 * (Real.pi : ℂ) * Complex.I *
        ∑ w : InfinitePlace F, (realEmb w (Q_E8 (x₀ + fun i ↦ (y i : F))) : ℂ) * z w) =
        L y := by
      ext z
      simp [L, Finset.mul_sum, mul_assoc]
    have hexp : f y = fun z ↦ Complex.exp (L y z) :=
      funext fun z ↦ congrArg Complex.exp (congrFun hlin z)
    have hdf : df y z = Complex.exp (L y z) • L y := by
      simp [df, hexp]
    rw [hexp, hdf]
    exact (L y).hasFDerivAt.cexp
  have hf_eq (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : InfinitePlace F → ℂ)
      (hz : z ∈ halfSpaceSet F) :
      f y z = eF (Q_E8 (x₀ + fun i ↦ (y i : F))) (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
    simp [f, eF, UpperHalfPlane.ofComplex_apply_of_im_pos (hz _)]
  have hnorm_f (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : InfinitePlace F → ℂ)
      (hz : z ∈ U) :
      ‖f y z‖ ≤ Real.exp (-Real.pi * δ * ‖toE8 (x₀ + fun i ↦ (y i : F))‖ ^ 2) := by
    rw [hf_eq y z (hU_sub hz)]
    exact norm_eF_Q_E8_le fun w ↦ by
      have hw := hz w (Set.mem_univ w)
      simpa [UpperHalfPlane.ofComplex_apply_of_im_pos (hU_sub hz w)] using hw.le
  have hnorm_df (y : Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F)) (z : InfinitePlace F → ℂ)
      (hz : z ∈ U) :
      ‖df y z‖ ≤ (2 / δ) *
        Real.exp (-Real.pi * (δ / 2) * ‖toE8 (x₀ + fun i ↦ (y i : F))‖ ^ 2) := by
    let u := x₀ + fun i ↦ (y i : F)
    have hL_bd : ‖L y‖ ≤ Real.pi * ‖toE8 u‖ ^ 2 := by
      have h1 : ‖L y‖ ≤ ∑ w : InfinitePlace F,
          ‖(2 * (Real.pi : ℂ) * Complex.I * (realEmb w (Q_E8 u) : ℂ)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w‖ :=
        norm_sum_le _ _
      refine h1.trans ?_
      have hterm (w : InfinitePlace F) :
          ‖(2 * (Real.pi : ℂ) * Complex.I * (realEmb w (Q_E8 u) : ℂ)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w‖ ≤
            2 * Real.pi * realEmb w (Q_E8 u) := by
        have hw0 : 0 ≤ realEmb w (Q_E8 u) := by
          have hq : realEmb w (Q_E8 u) = Q_E8 (fun i ↦ realEmb w (u i)) := by
            simp only [Q_E8, map_sub, map_add, map_sum, map_pow, map_mul]
          rw [hq]; exact Q_E8_nonneg _
        have hproj : ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            simpa using norm_le_pi_norm v w
        calc ‖(2 * (Real.pi : ℂ) * Complex.I * (realEmb w (Q_E8 u) : ℂ)) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w‖
            = ‖2 * (Real.pi : ℂ) * Complex.I * (realEmb w (Q_E8 u) : ℂ)‖ *
                ‖ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w‖ :=
              norm_smul _ _
          _ ≤ (2 * Real.pi * realEmb w (Q_E8 u)) * 1 := by
              refine mul_le_mul ?_ hproj (norm_nonneg _) (by positivity)
              simp [Complex.norm_I, abs_of_nonneg Real.pi_pos.le,
                abs_of_nonneg hw0]
          _ = 2 * Real.pi * realEmb w (Q_E8 u) := mul_one _
      calc ∑ w, ‖_‖ ≤ ∑ w : InfinitePlace F, 2 * Real.pi * realEmb w (Q_E8 u) :=
            Finset.sum_le_sum fun w _ ↦ hterm w
        _ = Real.pi * (2 * ∑ w : InfinitePlace F, realEmb w (Q_E8 u)) := by
            simp_rw [← Finset.mul_sum]; ring
        _ = Real.pi * ‖toE8 u‖ ^ 2 := by rw [← norm_sq_toE8 u]
    have hexp_bd (r : ℝ) (hr : 0 ≤ r) :
        Real.pi * r * Real.exp (-Real.pi * δ * r) ≤
          (2 / δ) * Real.exp (-Real.pi * (δ / 2) * r) := by
      have hlin : Real.pi * (δ / 2) * r + 1 ≤ Real.exp (Real.pi * (δ / 2) * r) := by
        simpa [add_comm] using Real.add_one_le_exp (Real.pi * (δ / 2) * r)
      have hle : Real.pi * r ≤ (2 / δ) * Real.exp (Real.pi * (δ / 2) * r) := by
        have hpos : 0 < δ / 2 := half_pos hδ
        have h1 : (δ / 2) * (Real.pi * r) ≤ Real.exp (Real.pi * (δ / 2) * r) := by linarith
        calc Real.pi * r = (2 / δ) * ((δ / 2) * (Real.pi * r)) := by
              field_simp [hδ.ne']
          _ ≤ (2 / δ) * Real.exp (Real.pi * (δ / 2) * r) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      calc Real.pi * r * Real.exp (-Real.pi * δ * r)
          ≤ (2 / δ) * Real.exp (Real.pi * (δ / 2) * r) * Real.exp (-Real.pi * δ * r) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = (2 / δ) * Real.exp (-Real.pi * (δ / 2) * r) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc ‖df y z‖ = ‖f y z‖ * ‖L y‖ := norm_smul _ _
      _ ≤ Real.exp (-Real.pi * δ * ‖toE8 u‖ ^ 2) * (Real.pi * ‖toE8 u‖ ^ 2) :=
          mul_le_mul (hnorm_f y z hz) hL_bd (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.pi * ‖toE8 u‖ ^ 2 * Real.exp (-Real.pi * δ * ‖toE8 u‖ ^ 2) := mul_comm _ _
      _ ≤ (2 / δ) * Real.exp (-Real.pi * (δ / 2) * ‖toE8 u‖ ^ 2) :=
          hexp_bd _ (sq_nonneg _)
  have hunif_df : TendstoUniformlyOn
      (fun (s : Finset (Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F))) z ↦ ∑ y ∈ s, df y z)
      (fun z ↦ ∑' y, df y z) atTop U :=
    tendstoUniformlyOn_tsum ((summable_exp_latE8 x₀ I (half_pos hδ)).mul_left (2 / δ)) hnorm_df
  have hsum_f (z : InfinitePlace F → ℂ) (hz : z ∈ U) :
      Tendsto (fun (s : Finset (Fin 8 → (I : FractionalIdeal (𝓞 F)⁰ F))) ↦ ∑ y ∈ s, f y z)
        atTop (𝓝 (∑' y, f y z)) :=
    (Summable.of_norm_bounded (summable_exp_latE8 x₀ I hδ) fun y ↦ hnorm_f y z hz).hasSum
  have hfd : HasFDerivAt (fun z ↦ ∑' y, f y z) (∑' y, df y z₀) z₀ :=
    hasFDerivAt_of_tendstoUniformlyOn hU_open hunif_df
      (fun s z _ ↦ HasFDerivAt.fun_sum fun y _ ↦ hf_hasFDeriv y z) hsum_f hz₀U
  have heq_U : Set.EqOn
      (fun z ↦ thetaAdelic (boxIndicator I x₀) (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (fun z ↦ ∑' y, f y z) U := fun z hz ↦ by
    dsimp only
    rw [thetaAdelic_box_eq]
    exact tsum_congr fun y ↦ (hf_eq y z (hU_sub hz)).symm
  exact (hfd.differentiableAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU_open.mem_nhds hz₀U) heq_U)).differentiableWithinAt

theorem isHolomorphic_thetaAdelic {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    IsHolomorphic (thetaAdelic Φ) := by
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΦ
  have hfn : Φ = ∑ b ∈ s, c b • boxIndicator I b := by
    ext x; simp [Finset.sum_apply, hc x]
  rw [hfn, thetaAdelic_sum s _ fun b _ ↦ Submodule.smul_mem _ _ (boxIndicator_mem_TestFn I b)]
  refine Finset.sum_induction _ IsHolomorphic (fun _ _ ha hb ↦ ha.add hb)
    (isHolomorphic_zero (F := F)) fun b _ ↦ ?_
  rw [thetaAdelic_smul]
  exact (isHolomorphic_thetaAdelic_box I b).smul (c b)

end Lib.HilbertModularForms.Silliman.Theta
