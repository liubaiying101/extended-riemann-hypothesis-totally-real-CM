module

public import Lib.HilbertModularForms.Petersson.PGL2Action
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Lib.HilbertModularForms.Petersson.Integrability
import Lib.HilbertModularForms.Petersson.Measure
import Mathlib.Tactic.TypeStar

/-!
# The Petersson inner product core on Hilbert cusp forms

Defines the adelic Petersson pairing `peterssonInnerLevel k U f g` over any compact open level
`U ≤ GL₂(𝔸ᶠ)` and its specialization `peterssonInner k 𝔫` on `CuspForms k (K1 𝔫)`. Proves
sesquilinearity (linear in the second argument, conjugate-linear in the first), conjugate symmetry,
and positive-definiteness, assembling `peterssonInnerCore : InnerProductSpace.Core ℂ (CuspForms k (K1 𝔫))`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### Definitions -/

/-- Sum of quotient integrals over all double cosets in `GL₂⁺(F) \ GL₂(𝔸ᶠ) / U`. -/
def rawAdelicIntegral (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (Φ : HilbertHalfSpace F → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) : ℂ :=
  ∑ᶠ d : DoubleCosetSpace (F := F) U, ∫ z, Φ z d.out ∂(quotMeasureAt U d.out)

/-- Level-`U` Petersson pairing on adelic functions. -/
def peterssonInnerLevel (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (f g : AdelicFn F) : ℂ :=
  rawAdelicIntegral U (peterssonIntegrand k f g)

/-- Petersson inner product on `S_k(K₁(𝔫))` (linear in the second argument). -/
def peterssonInner (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f g : CuspForms (F := F) k (K1 𝔫)) : ℂ :=
  peterssonInnerLevel k (K1 𝔫) f.1 g.1

/-! ### Component-sum representation and sesquilinear inner-product properties -/

omit [NumberField.IsTotallyReal F] in
private theorem isOpen_K1 (𝔫 : (Ideal (𝓞 F))⁰) :
    IsOpen (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
  isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)

omit [NumberField.IsTotallyReal F] in
private theorem isCompact_K1 (𝔫 : (Ideal (𝓞 F))⁰) :
    IsCompact (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
  isCompact_level1 F 𝔫.1

omit [NumberField.IsTotallyReal F] in
private theorem continuous_of_isHolomorphic {φ : HilbertHalfSpace F → ℂ} (hφ : IsHolomorphic φ) :
    Continuous φ := by
  let ι : HilbertHalfSpace F → InfinitePlace F → ℂ := fun z w ↦ (z w : ℂ)
  have hι : Continuous ι :=
    continuous_pi fun w ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply w)
  have hmaps : ∀ z, ι z ∈ halfSpaceSet F := fun z w ↦ (z w).im_pos
  have hcomp : Continuous (fun z ↦ φ fun w ↦ UpperHalfPlane.ofComplex (ι z w)) :=
    hφ.continuousOn.comp_continuous hι hmaps
  have heq : (fun z ↦ φ fun w ↦ UpperHalfPlane.ofComplex (ι z w)) = φ := by
    funext z; congr 1; funext w
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z w).im_pos, UpperHalfPlane.mk_coe]
  exact heq ▸ hcomp

omit [NumberField.IsTotallyReal F] in
private theorem continuous_prod_im :
    Continuous (fun z : HilbertHalfSpace F ↦ ∏ w : InfinitePlace F, (z w).im) := by
  classical
  have h : ∀ s : Finset (InfinitePlace F),
      Continuous (fun z : HilbertHalfSpace F ↦ ∏ w ∈ s, (z w).im) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert w s hws ih =>
      simp_rw [Finset.prod_insert hws]
      exact (UpperHalfPlane.continuous_im.comp (continuous_apply w)).mul ih
  exact h Finset.univ

theorem continuous_peterssonIntegrand {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {f g : AdelicFn F} (hf : f ∈ ModularForms k U) (hg : g ∈ ModularForms k U)
    (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Continuous (fun z ↦ peterssonIntegrand k f g z h) := by
  have hf' := continuous_of_isHolomorphic (hf.1.2 h)
  have hg' := continuous_of_isHolomorphic (hg.1.2 h)
  have hpow : Continuous (fun z : HilbertHalfSpace F ↦
      (((∏ w : InfinitePlace F, (z w).im) ^ k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp <|
      (continuous_prod_im (F := F)).zpow₀ k fun z ↦
        Or.inl (Finset.prod_pos fun w _ ↦ (z w).im_pos).ne'
  exact ((Complex.continuous_conj.comp hf').mul hg').mul hpow

private theorem mul_finsum_complex {α : Type*} (a : ℂ) (F : α → ℂ) :
    (∑ᶠ i, a * F i) = a * ∑ᶠ i, F i := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hfin : (Function.support F).Finite
    · exact (smul_finsum' a hfin).symm
    · have hfin' : ¬ (Function.support (fun i ↦ a * F i)).Finite := by
        rwa [show Function.support (fun i ↦ a * F i) = Function.support F by ext i; simp [ha]]
      rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hfin', mul_zero]

theorem peterssonInner_eq_sum_narrowClass (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (NarrowClassGroup F)] (f g : CuspForms (F := F) k (K1 𝔫)) :
    peterssonInner k 𝔫 f g =
      ∑ c : NarrowClassGroup F,
        ∫ z, peterssonIntegrand k f.1 g.1 z (componentRep P c)
          ∂(quotMeasureAt (K1 𝔫) (componentRep P c)) := by
  let e : NarrowClassGroup F ≃ DoubleCosetSpace (F := F) (K1 𝔫) :=
    Equiv.ofBijective (fun c ↦ Quotient.mk (doubleCosetSetoid (K1 𝔫)) (componentRep P c))
      ⟨fun c₁ c₂ h ↦ by
          obtain ⟨γ, hγ, u, hu, heq⟩ := Quotient.exact h
          exact ((exists_eq_mul_componentRep_mul P 𝔫 (componentRep P c₂)).unique
            ⟨γ, hγ, u, hu, heq⟩ ⟨1, one_mem _, 1, one_mem _, by simp⟩),
        fun d ↦ by
          obtain ⟨c, ⟨γ, hγ, u, hu, heq⟩, -⟩ := exists_eq_mul_componentRep_mul P 𝔫 d.out
          exact ⟨c, by rw [← Quotient.out_eq d]; exact Quotient.sound ⟨γ, hγ, u, hu, heq⟩⟩⟩
  let _ : Fintype (DoubleCosetSpace (F := F) (K1 𝔫)) := Fintype.ofEquiv _ e
  rw [peterssonInner, peterssonInnerLevel, rawAdelicIntegral, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrel : (doubleCosetSetoid (F := F) (K1 𝔫)).r (componentRep P c) (e c).out :=
    Quotient.exact (Quotient.out_eq (e c)).symm
  exact integral_quotMeasureAt_congr_doubleCoset (isOpen_K1 𝔫) (isCompact_K1 𝔫)
    (fun h ↦ (continuous_peterssonIntegrand f.2.1 g.2.1 h).measurable)
    (fun γ hγ u hu z h ↦ peterssonIntegrand_smul_eq f.2.1 g.2.1 hγ hu z h) hrel

theorem peterssonInnerLevel_add_right {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f g₁ g₂ : AdelicFn F} (hf : f ∈ CuspForms k U) (hg₁ : g₁ ∈ CuspForms k U)
    (hg₂ : g₂ ∈ CuspForms k U) :
    peterssonInnerLevel k U f (g₁ + g₂) =
      peterssonInnerLevel k U f g₁ + peterssonInnerLevel k U f g₂ := by
  have := finite_doubleCosetSpace_of_isOpen hopen
  simp only [peterssonInnerLevel, rawAdelicIntegral]
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun d ↦ ?_
  have hcongr : (fun z ↦ peterssonIntegrand k f (g₁ + g₂) z d.out) =
      fun z ↦ peterssonIntegrand k f g₁ z d.out + peterssonIntegrand k f g₂ z d.out := by
    ext z; simp only [peterssonIntegrand, Pi.add_apply]; ring
  rw [hcongr]
  exact integral_add (integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf hg₁ d.out)
    (integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf hg₂ d.out)

theorem peterssonInnerLevel_add_left {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f₁ f₂ g : AdelicFn F} (hf₁ : f₁ ∈ CuspForms k U) (hf₂ : f₂ ∈ CuspForms k U)
    (hg : g ∈ CuspForms k U) :
    peterssonInnerLevel k U (f₁ + f₂) g =
      peterssonInnerLevel k U f₁ g + peterssonInnerLevel k U f₂ g := by
  have := finite_doubleCosetSpace_of_isOpen hopen
  simp only [peterssonInnerLevel, rawAdelicIntegral]
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun d ↦ ?_
  have hcongr : (fun z ↦ peterssonIntegrand k (f₁ + f₂) g z d.out) =
      fun z ↦ peterssonIntegrand k f₁ g z d.out + peterssonIntegrand k f₂ g z d.out := by
    ext z; simp only [peterssonIntegrand, Pi.add_apply, map_add]; ring
  rw [hcongr]
  exact integral_add (integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf₁ hg d.out)
    (integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf₂ hg d.out)

theorem peterssonInnerLevel_smul_right (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (a : ℂ) (f g : AdelicFn F) :
    peterssonInnerLevel k U f (a • g) = a * peterssonInnerLevel k U f g := by
  simp only [peterssonInnerLevel, rawAdelicIntegral]
  have hcongr : ∀ d : DoubleCosetSpace (F := F) U,
      ∫ z, peterssonIntegrand k f (a • g) z d.out ∂(quotMeasureAt U d.out) =
        a * ∫ z, peterssonIntegrand k f g z d.out ∂(quotMeasureAt U d.out) := by
    intro d
    rw [← integral_const_mul]
    congr 1; ext z; simp only [peterssonIntegrand, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hcongr]
  exact mul_finsum_complex a _

theorem peterssonInnerLevel_smul_left (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (a : ℂ) (f g : AdelicFn F) :
    peterssonInnerLevel k U (a • f) g = starRingEnd ℂ a * peterssonInnerLevel k U f g := by
  simp only [peterssonInnerLevel, rawAdelicIntegral]
  have hcongr : ∀ d : DoubleCosetSpace (F := F) U,
      ∫ z, peterssonIntegrand k (a • f) g z d.out ∂(quotMeasureAt U d.out) =
        starRingEnd ℂ a * ∫ z, peterssonIntegrand k f g z d.out ∂(quotMeasureAt U d.out) := by
    intro d
    rw [← integral_const_mul]
    congr 1; ext z; simp only [peterssonIntegrand, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  simp_rw [hcongr]
  exact mul_finsum_complex (starRingEnd ℂ a) _

theorem peterssonInnerLevel_zero_right (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (f : AdelicFn F) : peterssonInnerLevel k U f 0 = 0 := by
  simpa using peterssonInnerLevel_smul_right k U 0 f 0

theorem peterssonInnerLevel_zero_left (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (g : AdelicFn F) : peterssonInnerLevel k U 0 g = 0 := by
  simpa using peterssonInnerLevel_smul_left k U 0 0 g

theorem peterssonInnerLevel_conj_symm (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (f g : AdelicFn F) :
    starRingEnd ℂ (peterssonInnerLevel k U f g) = peterssonInnerLevel k U g f := by
  simp only [peterssonInnerLevel, rawAdelicIntegral]
  let F_sum : DoubleCosetSpace (F := F) U → ℂ := fun d ↦
    ∫ z, peterssonIntegrand k f g z d.out ∂(quotMeasureAt U d.out)
  have hmap : starRingEnd ℂ (∑ᶠ d, F_sum d) = ∑ᶠ d, starRingEnd ℂ (F_sum d) := by
    by_cases hfin : (Function.support F_sum).Finite
    · exact map_finsum (starRingEnd ℂ).toAddMonoidHom hfin
    · have hfin' : ¬ (Function.support (fun d ↦ starRingEnd ℂ (F_sum d))).Finite := by
        rwa [show Function.support (fun d ↦ starRingEnd ℂ (F_sum d)) = Function.support F_sum by
          ext d; simp]
      rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hfin', map_zero]
  change starRingEnd ℂ (∑ᶠ d, F_sum d) = _
  rw [hmap]
  refine finsum_congr fun d ↦ ?_
  dsimp only [F_sum]
  rw [← integral_conj]
  congr 1; ext z
  simp only [peterssonIntegrand, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Complex.conj_ofReal]
  ring

theorem peterssonInnerLevel_self_re_nonneg {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f : AdelicFn F} (hf : f ∈ CuspForms k U) :
    0 ≤ (peterssonInnerLevel k U f f).re := by
  have := finite_doubleCosetSpace_of_isOpen hopen
  let _ := Fintype.ofFinite (DoubleCosetSpace (F := F) U)
  simp only [peterssonInnerLevel, rawAdelicIntegral, finsum_eq_sum_of_fintype, Complex.re_sum]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  have hint := integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf hf d.out
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_nonneg fun z ↦ ?_
  simp only [Complex.reCLM_apply, peterssonIntegrand, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (sq_nonneg _) (zpow_nonneg (Finset.prod_nonneg fun w _ ↦ (z w).im_pos.le) k)

theorem peterssonInnerLevel_self_im_eq_zero (k : ℤ) (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (f : AdelicFn F) : (peterssonInnerLevel k U f f).im = 0 :=
  Complex.conj_eq_iff_im.mp (peterssonInnerLevel_conj_symm k U f f)

theorem peterssonInnerLevel_pos_def {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f : AdelicFn F} (hf : f ∈ CuspForms k U) (hne : f ≠ 0) :
    0 < (peterssonInnerLevel k U f f).re ∧ (peterssonInnerLevel k U f f).im = 0 := by
  refine ⟨?_, peterssonInnerLevel_self_im_eq_zero k U f⟩
  have := finite_doubleCosetSpace_of_isOpen hopen
  let _ := Fintype.ofFinite (DoubleCosetSpace (F := F) U)
  have hne' : ∃ z₀ h₀, f z₀ h₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext fun z ↦ funext fun g ↦ h z g)
  obtain ⟨z₀, h₀, hfz₀⟩ := hne'
  let d₀ : DoubleCosetSpace (F := F) U := Quotient.mk (doubleCosetSetoid U) h₀
  obtain ⟨γ, hγ, u, hu, hd₀⟩ := Quotient.exact (Quotient.out_eq d₀).symm
  let z₁ := γ • z₀
  let h₁ := d₀.out
  let g_real (z : HilbertHalfSpace F) : ℝ :=
    ‖f z h₁‖ ^ 2 * (∏ w : InfinitePlace F, (z w).im) ^ k
  have hg_cont : Continuous g_real :=
    ((continuous_of_isHolomorphic (hf.1.1.2 h₁)).norm.pow 2).mul
      ((continuous_prod_im (F := F)).zpow₀ k fun z ↦
        Or.inl (Finset.prod_pos fun w _ ↦ (z w).im_pos).ne')
  have hg_nonneg : ∀ z, 0 ≤ g_real z := fun z ↦
    mul_nonneg (sq_nonneg _) (zpow_nonneg (Finset.prod_nonneg fun w _ ↦ (z w).im_pos.le) k)
  have hre_eq : ∀ z h, (peterssonIntegrand k f f z h).re =
      ‖f z h‖ ^ 2 * (∏ w : InfinitePlace F, (z w).im) ^ k := fun z h ↦ by
    simp only [peterssonIntegrand, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos_val : 0 < g_real z₁ := by
    have heq := congr_arg Complex.re (peterssonIntegrand_smul_eq hf.1 hf.1 hγ hu z₀ h₀)
    dsimp only [g_real]
    rw [← hre_eq z₁ h₁, show z₁ = γ • z₀ from rfl, show h₁ = diagEmb γ * h₀ * u from hd₀, heq,
      hre_eq]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hfz₀))
      (zpow_pos (Finset.prod_pos fun w _ ↦ (z₀ w).im_pos) k)
  set c := g_real z₁ / 2
  have hc : 0 < c := half_pos hpos_val
  let s : Set (HilbertHalfSpace F) := g_real ⁻¹' Set.Ioi c
  have hs_open : IsOpen s := isOpen_Ioi.preimage hg_cont
  have hz₁_s : z₁ ∈ s := by simp [s, c, half_lt_self_iff.mpr hpos_val]
  have hs_inv : ∀ q : PGammaAt U h₁, ∀ z ∈ s, q • z ∈ s := fun q z hz ↦ by
    obtain ⟨δ, ⟨hδ_pos, v, hv, hv_eq⟩, hδq⟩ := q.2
    have hdv : diagEmb δ * h₁ * v⁻¹ = h₁ := by
      have : diagEmb δ = h₁ * v * h₁⁻¹ := hv_eq.symm
      rw [this]; group
    have hqsmul : q • z = δ • z := by change q.1 • z = _; rw [← hδq, pgl2Mk_smul]
    change c < g_real (q • z)
    rw [hqsmul, show g_real (δ • z) = (peterssonIntegrand k f f (δ • z) h₁).re from (hre_eq _ _).symm,
      ← hdv, peterssonIntegrand_smul_eq hf.1 hf.1 hδ_pos (inv_mem hv) z h₁, hre_eq]
    exact hz
  let μ := quotMeasureAt U h₁
  have : IsFiniteMeasure μ := isFiniteMeasure_quotMeasureAt hopen hcpt h₁
  have hμs_pos : 0 < μ s := quotMeasureAt_pos_of_isOpen hopen hcpt h₁ hs_open ⟨z₁, hz₁_s⟩ hs_inv
  have hμs_real_pos : 0 < (μ s).toReal :=
    ENNReal.toReal_pos hμs_pos.ne' (measure_ne_top μ s)
  have hint_c : Integrable (fun z ↦ peterssonIntegrand k f f z h₁) μ :=
    integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf hf h₁
  have hint_g : Integrable g_real μ := by
    convert hint_c.re using 1; ext z; exact (hre_eq z h₁).symm
  have hset_le : c * (μ s).toReal ≤ ∫ z, g_real z ∂μ := by
    have hle : ∫ z in s, c ∂μ ≤ ∫ z in s, g_real z ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_lt_top μ s).ne) hint_g.integrableOn
        hs_open.measurableSet fun z hz ↦ le_of_lt hz
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle.trans (setIntegral_le_integral hint_g (Filter.Eventually.of_forall hg_nonneg))
  have hd₀_pos : 0 < (∫ z, peterssonIntegrand k f f z d₀.out ∂(quotMeasureAt U d₀.out)).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    simp only [Complex.reCLM_apply, hre_eq _ h₁]
    exact lt_of_lt_of_le (mul_pos hc hμs_real_pos) hset_le
  simp only [peterssonInnerLevel, rawAdelicIntegral, finsum_eq_sum_of_fintype, Complex.re_sum]
  refine (Finset.single_le_sum (fun d _ ↦ ?_) (Finset.mem_univ d₀)).trans_lt' hd₀_pos
  have hint_d := integrable_peterssonIntegrand_quotMeasureAt hopen hcpt hf hf d.out
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_d]
  refine integral_nonneg fun z ↦ ?_
  simp only [Complex.reCLM_apply, hre_eq z d.out]
  exact mul_nonneg (sq_nonneg _) (zpow_nonneg (Finset.prod_nonneg fun w _ ↦ (z w).im_pos.le) k)

theorem peterssonInner_add_right {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (f g₁ g₂ : CuspForms (F := F) k (K1 𝔫)) :
    peterssonInner k 𝔫 f (g₁ + g₂) = peterssonInner k 𝔫 f g₁ + peterssonInner k 𝔫 f g₂ :=
  peterssonInnerLevel_add_right (isOpen_K1 𝔫) (isCompact_K1 𝔫) f.2 g₁.2 g₂.2

theorem peterssonInner_add_left {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (f₁ f₂ g : CuspForms (F := F) k (K1 𝔫)) :
    peterssonInner k 𝔫 (f₁ + f₂) g = peterssonInner k 𝔫 f₁ g + peterssonInner k 𝔫 f₂ g :=
  peterssonInnerLevel_add_left (isOpen_K1 𝔫) (isCompact_K1 𝔫) f₁.2 f₂.2 g.2

theorem peterssonInner_smul_right {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (a : ℂ)
    (f g : CuspForms (F := F) k (K1 𝔫)) :
    peterssonInner k 𝔫 f (a • g) = a * peterssonInner k 𝔫 f g :=
  peterssonInnerLevel_smul_right k (K1 𝔫) a f.1 g.1

theorem peterssonInner_smul_left {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (a : ℂ)
    (f g : CuspForms (F := F) k (K1 𝔫)) :
    peterssonInner k 𝔫 (a • f) g = starRingEnd ℂ a * peterssonInner k 𝔫 f g :=
  peterssonInnerLevel_smul_left k (K1 𝔫) a f.1 g.1

theorem peterssonInner_conj_symm {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (f g : CuspForms (F := F) k (K1 𝔫)) :
    starRingEnd ℂ (peterssonInner k 𝔫 f g) = peterssonInner k 𝔫 g f :=
  peterssonInnerLevel_conj_symm k (K1 𝔫) f.1 g.1

theorem peterssonInner_self_re_nonneg {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (f : CuspForms (F := F) k (K1 𝔫)) :
    0 ≤ (peterssonInner k 𝔫 f f).re :=
  peterssonInnerLevel_self_re_nonneg (isOpen_K1 𝔫) (isCompact_K1 𝔫) f.2

theorem peterssonInner_pos_def {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (f : CuspForms (F := F) k (K1 𝔫)) (hf : f ≠ 0) :
    0 < (peterssonInner k 𝔫 f f).re ∧ (peterssonInner k 𝔫 f f).im = 0 :=
  peterssonInnerLevel_pos_def (isOpen_K1 𝔫) (isCompact_K1 𝔫) f.2 (fun h ↦ hf (Subtype.ext h))

theorem peterssonInner_definite {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : CuspForms (F := F) k (K1 𝔫)} (hf : peterssonInner k 𝔫 f f = 0) : f = 0 := by
  by_contra hne
  exact (peterssonInner_pos_def f hne).1.ne' (by simp [hf])

/-- Bundled `InnerProductSpace.Core ℂ (CuspForms k (K1 𝔫))` induced by `peterssonInner`. -/
@[instance_reducible]
def peterssonInnerCore (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    InnerProductSpace.Core ℂ (CuspForms (F := F) k (K1 𝔫)) where
  inner f g := peterssonInner k 𝔫 f g
  conj_inner_symm f g := peterssonInner_conj_symm g f
  re_inner_nonneg f := peterssonInner_self_re_nonneg f
  definite _ hf := peterssonInner_definite hf
  add_left f₁ f₂ g := peterssonInner_add_left f₁ f₂ g
  smul_left f g a := peterssonInner_smul_left a f g

end Lib.HilbertModularForms
