module

public import Lib.HilbertModularForms.Eisenstein.QExpData
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.TypeStar

/-!
# Analytic Hilbert Eisenstein series by non-constant `q`-expansion (Decision H5)

Following G0-G Decision H5 (`g0_g_hmf_design.md §0`), we define the analytic Hilbert Eisenstein
series `eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂` via `Classical.epsilon` as the unique form in
`ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂)` whose non-constant `q`-expansion
coefficients equal `eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂` (DK §7.3, `dk.txt L2636–2657`).

Uniqueness (`eq_of_qExp_coeff_eq`) holds for every nonzero parallel weight `k ≠ 0` and every
level `𝔫` because any weight-`k` (`k ≠ 0`) Hilbert modular form whose non-constant Fourier
coefficients vanish is constant on every component and hence zero by modularity under lower
unipotent matrices in `Γ_λ(𝔫)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Divisibility `narrowRayModulus 𝔫₂ ∣ narrowRayModulus (𝔫₁ * 𝔫₂)`. -/
theorem narrowRayModulus_dvd_mul_left (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) :
    narrowRayModulus 𝔫₂ ∣ narrowRayModulus (𝔫₁ * 𝔫₂) :=
  Modulus.dvd_iff.mpr ⟨dvd_mul_left _ _, Finset.Subset.refl _⟩

/-- Product nebentypus character `χ₁ · χ₂` induced to `G_{𝔫₁ * 𝔫₂}^+`. -/
def inducedProdChar {A : Type*} [CommRing A] (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* Aˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* Aˣ) :
    NarrowRayClassGroup (𝔫₁ * 𝔫₂) →* Aˣ :=
  (χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂))) *
    (χ₂.comp (classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂)))

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Existence predicate for the analytic Hilbert Eisenstein series `E_k(χ₁, χ₂)` of weight `k`,
level `𝔫₁ * 𝔫₂`, and nebentypus `χ₁ · χ₂` (DK §7.3). -/
def HasEisensteinSeries (P : PolarizationData F) (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) : Prop :=
  ∃ f ∈ ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂),
    (qExp P k f).coeff = eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂

/-- The analytic Hilbert Eisenstein series `E_k(χ₁, χ₂)` defined via `Classical.epsilon` on its
non-constant `q`-expansion coefficients (G0-G Decision H5). -/
def eisensteinSeries (P : PolarizationData F) (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) : AdelicFn F :=
  Classical.epsilon fun f : AdelicFn F ↦
    f ∈ ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂) ∧
      (qExp P k f).coeff = eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂

/-! ### Uniqueness from non-constant `q`-expansion coefficients -/

/-- A Hilbert modular form of nonzero weight `k ≠ 0` is uniquely determined by its non-constant
`q`-expansion coefficients. -/
theorem eq_of_qExp_coeff_eq (P : PolarizationData F) {k : ℤ} (hk : k ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰)
    {f g : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (hg : g ∈ ModularForms k (K1 𝔫))
    (hcoeff : (qExp P k f).coeff = (qExp P k g).coeff) :
    f = g := by
  classical
  have hsub : f - g ∈ ModularForms k (K1 𝔫) := (ModularForms k (K1 𝔫)).sub_mem hf hg
  have hqsub : (qExp P k (f - g)).coeff = 0 := by
    have hlin := (qExpLinear P k).map_sub ⟨f, ModularForms_le_holomorphic k (K1 𝔫) hf⟩
      ⟨g, ModularForms_le_holomorphic k (K1 𝔫) hg⟩
    ext 𝔪
    have h1 := congrFun (congrArg Prod.fst hlin) 𝔪
    change (qExp P k (f - g)).coeff 𝔪 = (qExp P k f).coeff 𝔪 - (qExp P k g).coeff 𝔪 at h1
    simp [h1, hcoeff]
  refine sub_eq_zero.mp (component_injective P k 𝔫 hsub (ModularForms k (K1 𝔫)).zero_mem
    (funext fun c ↦ ?_))
  have hhol := component_isHolomorphic P c hsub
  have hbdd := component_isBigO P c hsub
  have hper : IsPeriodic (periodIdeal P c) (component P c (f - g)) := fun β hβ z ↦ by
    have hc := component_slash_eq P hsub ((unipotentAdd_mem_Gamma_iff P 𝔫 c β).mpr hβ)
    exact (slash_upperRightHom k β (component P c (f - g)) z).symm.trans (congrFun hc z)
  have hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ z,
      component P c (f - g) (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) =
        component P c (f - g) z := fun ε hε z ↦ by
    have hεpos := NumberField.mem_totallyPositiveIntegerUnits.mp hε
    have hnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by
      simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε hεpos
    have hc := congrFun (component_slash_eq P hsub (diag_unit_mem_Gamma P 𝔫 c hε)) z
    have hdet : ((diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det : F) =
        ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) := by simp [diagGLF]
    have hdn : detNormFactor k (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1) = 1 := by
      rw [detNormFactor, hdet, hnorm]; simp
    have hden (w : InfinitePlace F) :
        UpperHalfPlane.denom (toGLReal w
          (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (z w) = 1 := by
      simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
    rw [slash, automorphyFactor, hdn, Finset.prod_eq_one (fun w _ ↦ by rw [hden w, one_zpow]),
      one_mul, one_mul] at hc
    exact hc
  have hnf (cl : NarrowClassGroup F) : normFactor P k cl ≠ 0 := by
    have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))))
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
  have hfc0 : ∀ b : F, b ≠ 0 → fourierCoeff (periodIdeal P c) (component P c (f - g)) b = 0 := by
    intro b hb0
    by_contra hne
    have hbpos : NumberField.IsTotallyPositive b :=
      (fourierCoeff_support_totallyPositive hhol hper hbdd hunit hne).resolve_left hb0
    have hbd : b ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      by_contra hnot
      exact hne (fourierCoeff_eq_zero_of_not_mem_dual hhol hper hnot)
    rw [dual_periodIdeal] at hbd
    set 𝔪 := idealOfPosElem P c b
    have hspec := idealOfPosElem_spec P c hbd hb0
    have hc_eq : posGeneratorClass 𝔪 = c := by
      have hmk : NarrowClassGroup.mk0 𝔪 = c⁻¹ := by
        rw [← NarrowClassGroup.mk_mk0]
        have hunitI : FractionalIdeal.mk0 F 𝔪 =
            toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * (P.t c)⁻¹ :=
          Units.ext (by simpa [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal] using hspec)
        rw [hunitI, map_mul, map_inv, P.mk_t, ← NarrowClassGroup.mkPrincipal_apply,
          NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hbpos, one_mul]
      simp [posGeneratorClass, hmk]
    have hgen := posGenerator_spec P 𝔪
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ b =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P 𝔪) := by
      rw [hgen.2, hc_eq, hspec, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, mul_one]
    obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
    have hu' : ((u : 𝓞 F) : F) * b = posGenerator P 𝔪 := by
      simpa [Units.smul_def, Algebra.smul_def] using hu
    have hupos : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
      rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]
      intro w hw
      have h2 := NumberField.isTotallyPositive_iff.mp hgen.1 w hw
      rw [← hu', map_mul] at h2
      exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp hbpos w hw).le
    have hfeq : fourierCoeff (periodIdeal P c) (component P c (f - g)) b =
        fourierCoeff (periodIdeal P c) (component P c (f - g)) (posGenerator P 𝔪) := by
      rw [← hu']
      exact (fourierCoeff_unit_mul hhol hper hupos (hunit u hupos) b).symm
    have hq0 := congrFun hqsub 𝔪
    change fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
        (component P (posGeneratorClass 𝔪) (f - g)) (posGenerator P 𝔪) *
      normFactor P k (posGeneratorClass 𝔪) = 0 at hq0
    rw [hc_eq, ← hfeq] at hq0
    exact hne ((mul_eq_zero.mp hq0).resolve_right (hnf c))
  have hconst (z : HilbertHalfSpace F) :
      component P c (f - g) z = fourierCoeff (periodIdeal P c) (component P c (f - g)) 0 := by
    have hs := hasSum_fourier hhol hper hbdd hunit z
    let z0 : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)} :=
      ⟨0, FractionalIdeal.zero_mem _⟩
    have hts : (∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)},
        fourierCoeff (periodIdeal P c) (component P c (f - g)) b.1 * eF b.1 z) =
        fourierCoeff (periodIdeal P c) (component P c (f - g)) 0 := by
      rw [tsum_eq_single z0]
      · simp [z0, eF]
      · intro b hb
        have hb0 : b.1 ≠ 0 := fun h ↦ hb (Subtype.ext h)
        rw [hfc0 b.1 hb0, zero_mul]
    exact hs.tsum_eq.symm.trans hts
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    ((periodIdeal P c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)
  have hJ0 : J ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero (periodIdeal P c)))
    (by simpa using nonZeroDivisors.ne_zero 𝔫.2)
  obtain ⟨u, hu_mem, hu0⟩ : ∃ u ∈ J, u ≠ 0 := by
    by_contra! hzero
    exact hJ0 (FractionalIdeal.ext fun x ↦
      ⟨fun hx ↦ by simp [hzero x hx], fun hx ↦ by rw [show x = 0 by simpa using hx]; exact FractionalIdeal.zero_mem _⟩)
  let γ : GL (Fin 2) F :=
    ⟨!![1, 0; u, 1], !![1, 0; -u, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hγ_det : γ.det = 1 := Units.ext <| by simp [γ, Matrix.det_fin_two]
  have hγ : γ ∈ Gamma P 𝔫 c := (mem_Gamma_iff P 𝔫 c).mpr
    ⟨by rw [mem_GL2Plus_iff, hγ_det]; exact NumberField.isTotallyPositive_one,
      by simp [γ], by simp [γ, FractionalIdeal.zero_mem],
      by simpa [γ] using hu_mem, by simp [γ],
      by simp [γ, FractionalIdeal.zero_mem], ⟨1, by simp [hγ_det]⟩⟩
  let z₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  have hsl := congrFun (component_slash_eq P hsub hγ) z₀
  dsimp only [slash] at hsl
  rw [hconst (γ • z₀), hconst z₀] at hsl
  change automorphyFactor k γ z₀ *
      fourierCoeff (periodIdeal P c) (component P c (f - g)) 0 =
    fourierCoeff (periodIdeal P c) (component P c (f - g)) 0 at hsl
  have hdn : detNormFactor k γ = 1 := by simp [detNormFactor, hγ_det]
  have hden (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ) (z₀ w) = (realEmb w u : ℂ) * Complex.I + 1 := by
    simp [UpperHalfPlane.denom, toGLReal, γ, z₀]
  have hgt1 (w : InfinitePlace F) : 1 < ‖(realEmb w u : ℂ) * Complex.I + 1‖ := by
    have hru : realEmb w u ≠ 0 := (map_ne_zero (realEmb w)).mpr hu0
    have hsq : ‖(realEmb w u : ℂ) * Complex.I + 1‖ ^ 2 = 1 + (realEmb w u) ^ 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : ((realEmb w u : ℂ) * Complex.I + 1).re = 1 := by simp
      have him : ((realEmb w u : ℂ) * Complex.I + 1).im = realEmb w u := by simp
      rw [hre, him, Real.sq_sqrt (by positivity)]
      ring
    have h1 : (1 : ℝ) < ‖(realEmb w u : ℂ) * Complex.I + 1‖ ^ 2 := by linarith [sq_pos_of_ne_zero hru]
    nlinarith [norm_nonneg ((realEmb w u : ℂ) * Complex.I + 1)]
  let R : ℝ := ∏ w : InfinitePlace F, ‖(realEmb w u : ℂ) * Complex.I + 1‖
  have hR : 1 < R := by
    let w₀ : InfinitePlace F := Classical.arbitrary _
    have hge : 1 ≤ ∏ w ∈ Finset.univ.erase w₀, ‖(realEmb w u : ℂ) * Complex.I + 1‖ :=
      Finset.prod_induction _ (fun x ↦ 1 ≤ x) (fun _ _ hx hy ↦ one_le_mul_of_one_le_of_one_le hx hy)
        le_rfl (fun w _ ↦ (hgt1 w).le)
    have hsplit : R = ‖(realEmb w₀ u : ℂ) * Complex.I + 1‖ *
        ∏ w ∈ Finset.univ.erase w₀, ‖(realEmb w u : ℂ) * Complex.I + 1‖ :=
      (Finset.mul_prod_erase Finset.univ (fun w ↦ ‖(realEmb w u : ℂ) * Complex.I + 1‖)
        (Finset.mem_univ w₀)).symm
    rw [hsplit]
    nlinarith [hgt1 w₀]
  have hnorm_af : ‖automorphyFactor k γ z₀‖ = R ^ (-k) := by
    simp only [automorphyFactor, hdn, one_mul, hden, norm_prod, norm_zpow, R]
    exact Finset.prod_zpow (fun w ↦ ‖(realEmb w u : ℂ) * Complex.I + 1‖) Finset.univ (-k)
  have haf_ne : automorphyFactor k γ z₀ ≠ 1 := fun h1 ↦ by
    have hR1 : R ^ (-k) = 1 := by simpa [h1] using hnorm_af.symm
    exact (neg_ne_zero.mpr hk) ((zpow_eq_one_iff_right₀ (zero_le_one.trans hR.le) hR.ne').mp hR1)
  have hC0 : fourierCoeff (periodIdeal P c) (component P c (f - g)) 0 = 0 := by
    have hmul : (automorphyFactor k γ z₀ - 1) *
        fourierCoeff (periodIdeal P c) (component P c (f - g)) 0 = 0 := by linear_combination hsl
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr haf_ne)
  ext z
  exact (hconst z).trans hC0

/-- Corollary: for `k ≠ 0`, equal non-constant `q`-expansion coefficients force equal full
`q`-expansions (including all `∞`-constant terms). -/
theorem qExp_eq_of_coeff_eq (P : PolarizationData F) {k : ℤ} (hk : k ≠ 0) (𝔫 : (Ideal (𝓞 F))⁰)
    {f g : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (hg : g ∈ ModularForms k (K1 𝔫))
    (hcoeff : (qExp P k f).coeff = (qExp P k g).coeff) :
    qExp P k f = qExp P k g :=
  congrArg (qExp P k) (eq_of_qExp_coeff_eq P hk 𝔫 hf hg hcoeff)

/-! ### Basic specification and uniqueness of `eisensteinSeries` -/

theorem eisensteinSeries_mem (P : PolarizationData F) (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (h : HasEisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂) :
    eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ ∈
      ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂) :=
  (Classical.epsilon_spec h).1

theorem qExp_coeff_eisensteinSeries (P : PolarizationData F) (k : ℤ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰)
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (h : HasEisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂) :
    (qExp P k (eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂)).coeff = eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ :=
  (Classical.epsilon_spec h).2

theorem eisensteinSeries_unique (P : PolarizationData F) {k : ℤ} (hk : k ≠ 0)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂))
    (hcoeff : (qExp P k f).coeff = eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂) :
    f = eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ := by
  have hex : HasEisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ := ⟨f, hf, hcoeff⟩
  exact eq_of_qExp_coeff_eq P hk (𝔫₁ * 𝔫₂) (ModularFormsChar_le k _ _ hf)
    (ModularFormsChar_le k _ _ (eisensteinSeries_mem P k 𝔫₁ 𝔫₂ χ₁ χ₂ hex))
    (hcoeff.trans (qExp_coeff_eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ hex).symm)

theorem eisensteinSeries_independent_of_P (P₁ P₂ : PolarizationData F) {k : ℤ} (hk : k ≠ 0)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (h₁ : HasEisensteinSeries P₁ k 𝔫₁ 𝔫₂ χ₁ χ₂) :
    eisensteinSeries P₁ k 𝔫₁ 𝔫₂ χ₁ χ₂ = eisensteinSeries P₂ k 𝔫₁ 𝔫₂ χ₁ χ₂ := by
  have hf := eisensteinSeries_mem P₁ k 𝔫₁ 𝔫₂ χ₁ χ₂ h₁
  have hq : qExp P₂ k (eisensteinSeries P₁ k 𝔫₁ 𝔫₂ χ₁ χ₂) =
      qExp P₁ k (eisensteinSeries P₁ k 𝔫₁ 𝔫₂ χ₁ χ₂) :=
    qExp_independent_of_P P₂ P₁ (ModularFormsChar_le k _ _ hf)
  exact eisensteinSeries_unique P₂ hk 𝔫₁ 𝔫₂ χ₁ χ₂ hf
    (by rw [hq, qExp_coeff_eisensteinSeries P₁ k 𝔫₁ 𝔫₂ χ₁ χ₂ h₁])

end TotallyReal

end Lib.HilbertModularForms
