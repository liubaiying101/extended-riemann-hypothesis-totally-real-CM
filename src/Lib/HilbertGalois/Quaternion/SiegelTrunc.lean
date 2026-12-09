module

public import Lib.HilbertGalois.Quaternion.BergmanBase
public import Lib.HilbertModularForms.Petersson.PGL2Action
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Canonical `Γ_c(1)`-invariant Siegel cusp-height truncation on `HilbertHalfSpace F`

Defines the canonical cusp-height truncation `siegelTruncSet P c T` truncating all cusps
`ξ ∈ P¹(F)` symmetrically:
* `rowIdeal P c x y := x · I_c + y · 𝓞_F` for the polarization period ideal `I_c = (t_c 𝔡)⁻¹`.
* `siegelHeightAt P c z x y := prodIm z · N(rowIdeal P c x y)² / ∏_τ |τ(x) z_τ + τ(y)|²`.
* `siegelTruncSet P c T := {z | ∀ x y, (x ≠ 0 ∨ y ≠ 0) → siegelHeightAt P c z x y ≤ T}`.
* Proves exact `Gamma P 𝔫 c`- and `PGammaAt`-invariance (`siegelTruncSet_smul_iff`,
  `siegelTruncSet_smul_pGamma_iff`), closedness/measurability (`isClosed_siegelTruncSet`,
  `measurableSet_siegelTruncSet`), monotonicity (`siegelTruncSet_mono`), and pointwise exhaustion
  (`exists_mem_siegelTruncSet`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Fractional ideal `x · I_c + y · 𝓞_F` for the polarization period ideal `I_c = (t_c 𝔡)⁻¹`. -/
def rowIdeal (P : PolarizationData F) (c : NarrowClassGroup F) (x y : F) :
    FractionalIdeal (𝓞 F)⁰ F :=
  FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) +
    FractionalIdeal.spanSingleton (𝓞 F)⁰ y

/-- Canonical `Γ_c(1)`-invariant Siegel cusp height at `(x, y) ∈ F² \ {0}`. -/
def siegelHeightAt (P : PolarizationData F) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F) (x y : F) : ℝ :=
  prodIm z * ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) /
    ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ))

/-- `PΓ_c(𝔫)`-invariant Siegel truncation domain truncating all cusps `ξ ∈ P¹(F)` symmetrically. -/
def siegelTruncSet (P : PolarizationData F) (c : NarrowClassGroup F) (T : ℝ) :
    Set (HilbertHalfSpace F) :=
  {z | ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → siegelHeightAt P c z x y ≤ T}

omit [IsTotallyReal F] in
private lemma span_add_le (u v : F) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ (u + v) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ u + FractionalIdeal.spanSingleton (𝓞 F)⁰ v := by
  rw [FractionalIdeal.spanSingleton_le_iff_mem]
  exact Submodule.add_mem_sup (FractionalIdeal.mem_spanSingleton_self _ u)
    (FractionalIdeal.mem_spanSingleton_self _ v)

omit [IsTotallyReal F] in
private lemma rowIdeal_right_mul_le (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c) (x y : F) :
    rowIdeal P c (x * γ.1 0 0 + y * γ.1 1 0) (x * γ.1 0 1 + y * γ.1 1 1) ≤ rowIdeal P c x y := by
  obtain ⟨_, h00, h01, h10, h11, _, _⟩ := (mem_Gamma_iff P 𝔫 c).mp hγ
  set I : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
  have h10' : γ.1 1 0 ∈ (I⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : I⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ I⁻¹ := by
      calc I⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ I⁻¹ * 1 := by
            gcongr; exact FractionalIdeal.coeIdeal_le_one
        _ = I⁻¹ := mul_one _
    exact hle h10
  have hx00 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 0) * I ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I := by
    rw [map_mul]
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ x * FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ.1 0 0) * I
        ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ x * 1 * I := by
          gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr h00
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I := by rw [mul_one]
  have hy10 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y * γ.1 1 0) * I ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ y := by
    rw [map_mul, mul_assoc]
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ y * (FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ.1 1 0) * I)
        ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ y * (I⁻¹ * I) := by
          gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr h10'
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ y := by
          rw [inv_mul_cancel₀ (periodIdeal P c).ne_zero, mul_one]
  have hx01 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 1) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I := by
    rw [map_mul]; gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr h01
  have hy11 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y * γ.1 1 1) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ y := by
    rw [map_mul]
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ y * FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ.1 1 1)
        ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ y * 1 := by
          gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr h11
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ y := mul_one _
  have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 0 + y * γ.1 1 0) * I ≤ rowIdeal P c x y := by
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 0 + y * γ.1 1 0) * I
        ≤ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 0) +
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (y * γ.1 1 0)) * I := by
          gcongr; exact span_add_le _ _
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 0) * I +
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (y * γ.1 1 0) * I := add_mul _ _ _
      _ ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I + FractionalIdeal.spanSingleton (𝓞 F)⁰ y :=
          add_le_add hx00 hy10
  have h2 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (x * γ.1 0 1 + y * γ.1 1 1) ≤ rowIdeal P c x y :=
    (span_add_le _ _).trans (add_le_add hx01 hy11)
  exact sup_le h1 h2

omit [NumberField F] [IsTotallyReal F] in
private lemma row_mul_inv (γ : GL (Fin 2) F) (x y : F) :
    (x * γ.1 0 0 + y * γ.1 1 0) * γ⁻¹.1 0 0 + (x * γ.1 0 1 + y * γ.1 1 1) * γ⁻¹.1 1 0 = x ∧
    (x * γ.1 0 0 + y * γ.1 1 0) * γ⁻¹.1 0 1 + (x * γ.1 0 1 + y * γ.1 1 1) * γ⁻¹.1 1 1 = y := by
  have hmul : γ.1 * γ⁻¹.1 = 1 := γ.mul_inv
  have h00 : γ.1 0 0 * γ⁻¹.1 0 0 + γ.1 0 1 * γ⁻¹.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 0
  have h01 : γ.1 0 0 * γ⁻¹.1 0 1 + γ.1 0 1 * γ⁻¹.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 0) 1
  have h10 : γ.1 1 0 * γ⁻¹.1 0 0 + γ.1 1 1 * γ⁻¹.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 0
  have h11 : γ.1 1 0 * γ⁻¹.1 0 1 + γ.1 1 1 * γ⁻¹.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmul 1) 1
  exact ⟨by linear_combination x * h00 + y * h10, by linear_combination x * h01 + y * h11⟩

omit [IsTotallyReal F] in
private lemma rowIdeal_right_mul_gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c) (x y : F) :
    rowIdeal P c (x * γ.1 0 0 + y * γ.1 1 0) (x * γ.1 0 1 + y * γ.1 1 1) = rowIdeal P c x y := by
  refine le_antisymm (rowIdeal_right_mul_le P 𝔫 c hγ x y) ?_
  have hinv := rowIdeal_right_mul_le P 𝔫 c ((Gamma P 𝔫 c).inv_mem hγ)
    (x * γ.1 0 0 + y * γ.1 1 0) (x * γ.1 0 1 + y * γ.1 1 1)
  obtain ⟨hx, hy⟩ := row_mul_inv γ x y
  rwa [hx, hy] at hinv

theorem siegelHeightAt_smul_gamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c)
    (z : HilbertHalfSpace F) (x y : F) :
    siegelHeightAt P c (γ • z) x y =
      siegelHeightAt P c z (x * γ.1 0 0 + y * γ.1 1 0) (x * γ.1 0 1 + y * γ.1 1 1) := by
  have hγ_pos : γ ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c).mp hγ).1
  obtain ⟨u₀, hu₀⟩ := ((mem_Gamma_iff P 𝔫 c).mp hγ).2.2.2.2.2.2
  have hu₀' : ((u₀ : 𝓞 F) : F) = (γ.det : F) := congrArg Units.val hu₀
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (γ.det : F) :=
    NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ_pos) τ (IsTotallyReal.isReal τ)
  have hnorm_det : ∏ τ : InfinitePlace F, realEmb τ (γ.det : F) = 1 := by
    rw [prod_realEmb_eq_norm, ← hu₀']
    have h2 : |Algebra.norm ℤ (u₀ : 𝓞 F)| = 1 := by
      rcases Int.isUnit_iff.mp (u₀.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
    have habs : |(Algebra.norm ℚ ((u₀ : 𝓞 F) : F) : ℝ)| = 1 := by
      rw [← Algebra.coe_norm_int (u₀ : 𝓞 F), Rat.cast_intCast, ← Int.cast_abs, h2, Int.cast_one]
    have hpos : 0 < (Algebra.norm ℚ ((u₀ : 𝓞 F) : F) : ℝ) := by
      rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hu₀'.symm ▸ hdet_pos τ
    simpa [abs_of_pos hpos] using habs
  have hden_ne (τ : InfinitePlace F) : UpperHalfPlane.denom (toGLReal τ γ) (z τ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hprodIm : prodIm (γ • z) = prodIm z /
      ∏ τ : InfinitePlace F, Complex.normSq (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) := by
    have hterm (τ : InfinitePlace F) : ((γ • z) τ).im = realEmb τ (γ.det : F) * (z τ).im /
        Complex.normSq (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) := by
      have hdet_eq : ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : F) := by
        simp [toGLReal, RingHom.map_det]
      rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, hdet_eq,
        abs_of_pos (hdet_pos τ)]
    simp only [prodIm, hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, hnorm_det, one_mul]
  have hlin (τ : InfinitePlace F) :
      Complex.normSq ((realEmb τ x : ℂ) * ((γ • z) τ : ℂ) + (realEmb τ y : ℂ)) *
        Complex.normSq (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) =
      Complex.normSq ((realEmb τ (x * γ.1 0 0 + y * γ.1 1 0) : ℂ) * (z τ : ℂ) +
        (realEmb τ (x * γ.1 0 1 + y * γ.1 1 1) : ℂ)) := by
    rw [← map_mul]; congr 1
    have hdet_eq : 0 < ((toGLReal τ γ).det : ℝ) := by
      simpa [toGLReal, RingHom.map_det] using hdet_pos τ
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet_eq, add_mul,
      mul_div_assoc', div_mul_cancel₀ _ (hden_ne τ)]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal,
      Matrix.GeneralLinearGroup.map_apply, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  simp only [siegelHeightAt, rowIdeal_right_mul_gamma P 𝔫 c hγ, hprodIm]
  rw [div_mul_eq_mul_div, div_div,
    mul_comm (∏ τ, Complex.normSq (UpperHalfPlane.denom (toGLReal τ γ) (z τ))),
    ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun τ _ ↦ hlin τ

theorem siegelTruncSet_smul_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c)
    (T : ℝ) (z : HilbertHalfSpace F) :
    γ • z ∈ siegelTruncSet P c T ↔ z ∈ siegelTruncSet P c T := by
  have hlin_ne (g : GL (Fin 2) F) {x y : F} (h : x ≠ 0 ∨ y ≠ 0) :
      x * g.1 0 0 + y * g.1 1 0 ≠ 0 ∨ x * g.1 0 1 + y * g.1 1 1 ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨hx, hy⟩ := row_mul_inv g x y
    rw [h0.1, h0.2] at hx hy
    exact h.elim (fun h' ↦ h' (by simpa using hx.symm)) (fun h' ↦ h' (by simpa using hy.symm))
  constructor
  · intro hz x y hxy
    have hinv := hz (x * γ⁻¹.1 0 0 + y * γ⁻¹.1 1 0) (x * γ⁻¹.1 0 1 + y * γ⁻¹.1 1 1)
      (hlin_ne γ⁻¹ hxy)
    rw [siegelHeightAt_smul_gamma P 𝔫 c hγ] at hinv
    obtain ⟨hx, hy⟩ := row_mul_inv γ⁻¹ x y
    simp only [inv_inv] at hx hy
    rwa [hx, hy] at hinv
  · intro hz x y hxy
    rw [siegelHeightAt_smul_gamma P 𝔫 c hγ]
    exact hz _ _ (hlin_ne γ hxy)

theorem siegelTruncSet_smul_pGamma_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (q : PGammaAt (K1 𝔫) (componentRep P c))
    (T : ℝ) (z : HilbertHalfSpace F) :
    q • z ∈ siegelTruncSet P c T ↔ z ∈ siegelTruncSet P c T := by
  obtain ⟨γ, hγ, hq⟩ := q.2
  change q.1 • z ∈ _ ↔ _
  rw [← hq, pgl2Mk_smul]
  exact siegelTruncSet_smul_iff P 𝔫 c hγ T z

theorem isClosed_siegelTruncSet (P : PolarizationData F) (c : NarrowClassGroup F) (T : ℝ) :
    IsClosed (siegelTruncSet P c T) := by
  have heq : siegelTruncSet P c T =
      ⋂ p : {p : F × F // p.1 ≠ 0 ∨ p.2 ≠ 0}, {z | siegelHeightAt P c z p.1.1 p.1.2 ≤ T} := by
    ext z; simp [siegelTruncSet]
  rw [heq]
  refine isClosed_iInter fun ⟨⟨x, y⟩, hxy⟩ ↦ isClosed_le ?_ continuous_const
  have hprod_cont : Continuous (prodIm (F := F)) := by unfold prodIm; fun_prop
  have hden_cont : Continuous fun z : HilbertHalfSpace F ↦
      ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by
    fun_prop
  have hden_ne (z : HilbertHalfSpace F) :
      ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun τ _ ↦ (Complex.normSq_pos.mpr ?_).ne'
    intro h0
    rcases hxy with hx | hy
    · have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at him
      exact mul_ne_zero ((map_ne_zero (realEmb τ)).mpr hx) (z τ).im_pos.ne' him
    · have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at him
      have hx0 : realEmb τ x = 0 := (mul_eq_zero.mp him).resolve_right (z τ).im_pos.ne'
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hx0, zero_mul, sub_self, zero_add, Complex.zero_re] at hre
      exact (map_ne_zero (realEmb τ)).mpr hy hre
  exact (hprod_cont.mul continuous_const).div hden_cont hden_ne

theorem measurableSet_siegelTruncSet (P : PolarizationData F) (c : NarrowClassGroup F) (T : ℝ) :
    MeasurableSet (siegelTruncSet P c T) :=
  (isClosed_siegelTruncSet P c T).measurableSet

theorem siegelTruncSet_mono (P : PolarizationData F) (c : NarrowClassGroup F) {T₁ T₂ : ℝ}
    (h : T₁ ≤ T₂) : siegelTruncSet P c T₁ ⊆ siegelTruncSet P c T₂ :=
  fun _ hz x y hxy ↦ (hz x y hxy).trans h

omit [IsTotallyReal F] in
private lemma absNorm_anti_of_le {I J : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) (hle : I ≤ J) :
    FractionalIdeal.absNorm J ≤ FractionalIdeal.absNorm I := by
  have hJ : J ≠ 0 := fun h0 ↦ hI (le_antisymm (h0 ▸ hle) bot_le)
  have hle1 : J⁻¹ * I ≤ 1 := by
    calc J⁻¹ * I ≤ J⁻¹ * J := by gcongr
      _ = 1 := inv_mul_cancel₀ hJ
  obtain ⟨𝔞, h𝔞⟩ : ∃ 𝔞 : Ideal (𝓞 F), (𝔞 : FractionalIdeal (𝓞 F)⁰ F) = J⁻¹ * I := by
    refine ⟨(J⁻¹ * I : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.comap (Algebra.linearMap (𝓞 F) F), ?_⟩
    ext x
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      have hx1 : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := hle1 hx
      rw [FractionalIdeal.mem_one_iff] at hx1
      obtain ⟨a, rfl⟩ := hx1
      exact ⟨a, hx, rfl⟩
  have h𝔞_ne : 𝔞 ≠ ⊥ := by
    intro h0; apply mul_ne_zero (inv_ne_zero hJ) hI
    rw [← h𝔞, h0, FractionalIdeal.coeIdeal_bot]
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (J⁻¹ * I) := by
    rw [← h𝔞, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞_ne)
  have hposJ : (0 : ℚ) ≤ FractionalIdeal.absNorm J := FractionalIdeal.absNorm_nonneg J
  calc FractionalIdeal.absNorm J = FractionalIdeal.absNorm J * 1 := (mul_one _).symm
    _ ≤ FractionalIdeal.absNorm J * FractionalIdeal.absNorm (J⁻¹ * I) := mul_le_mul_of_nonneg_left h1 hposJ
    _ = FractionalIdeal.absNorm (J * (J⁻¹ * I)) := (map_mul _ _ _).symm
    _ = FractionalIdeal.absNorm I := by rw [← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

/-- Every point `z ∈ ℍ^F` belongs to `siegelTruncSet P c T` for all sufficiently large `T`. -/
theorem exists_mem_siegelTruncSet (P : PolarizationData F) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, z ∈ siegelTruncSet P c T := by
  set I : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
  refine ⟨max (prodIm z) (((FractionalIdeal.absNorm I : ℝ) ^ 2) / prodIm z), fun T hT x y hxy ↦ ?_⟩
  refine le_trans ?_ hT
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr rfl)
    have hrow : rowIdeal P c 0 y = FractionalIdeal.spanSingleton (𝓞 F)⁰ y := by
      simp [rowIdeal]
    have hnorm : ((FractionalIdeal.absNorm (rowIdeal P c 0 y) : ℝ) ^ 2) =
        ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ 0 : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by
      rw [hrow, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs, ← prod_realEmb_eq_norm,
        sq_abs, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      simp [Complex.normSq_ofReal, sq]
    have hden_pos : 0 < ∏ τ : InfinitePlace F,
        Complex.normSq ((realEmb τ 0 : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) :=
      Finset.prod_pos fun τ _ ↦ Complex.normSq_pos.mpr (by simpa using (map_ne_zero (realEmb τ)).mpr hy)
    rw [siegelHeightAt, hnorm, mul_div_cancel_right₀ _ hden_pos.ne']
    exact le_max_left _ _
  · have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I ≤ rowIdeal P c x y := le_sup_left
    have hne : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I ≠ 0 :=
      mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (periodIdeal P c).ne_zero
    have hNle : (FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ≤
        |(Algebra.norm ℚ x : ℝ)| * (FractionalIdeal.absNorm I : ℝ) := by
      have hq := absNorm_anti_of_le hne hsub
      rw [map_mul, FractionalIdeal.absNorm_span_singleton] at hq
      exact_mod_cast hq
    have hden_ge : ((Algebra.norm ℚ x : ℝ) ^ 2) * (prodIm z) ^ 2 ≤
        ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by
      rw [← prod_realEmb_eq_norm, prodIm, ← Finset.prod_pow, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun τ _ ↦ by positivity) ?_
      intro τ _
      have him : ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)).im = realEmb τ x * (z τ).im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [Complex.normSq_apply, him, ← sq, ← sq, mul_pow]
      linarith [sq_nonneg ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)).re]
    have hNx_pos : 0 < (Algebra.norm ℚ x : ℝ) ^ 2 := by
      have hNx : Algebra.norm ℚ x ≠ 0 := by rwa [ne_eq, Algebra.norm_eq_zero_iff]
      exact sq_pos_of_ne_zero (by exact_mod_cast hNx)
    have hprod_pos : 0 < prodIm z := prod_im_pos z
    have hden_pos : 0 < ∏ τ : InfinitePlace F,
        Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) :=
      lt_of_lt_of_le (mul_pos hNx_pos (sq_pos_of_pos hprod_pos)) hden_ge
    refine le_trans ?_ (le_max_right _ _)
    rw [siegelHeightAt, div_le_div_iff₀ hden_pos hprod_pos]
    have hsq : ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) ≤
        ((Algebra.norm ℚ x : ℝ) ^ 2) * ((FractionalIdeal.absNorm I : ℝ) ^ 2) := by
      have h1 := pow_le_pow_left₀ (by exact_mod_cast FractionalIdeal.absNorm_nonneg _) hNle 2
      rwa [mul_pow, sq_abs] at h1
    calc prodIm z * ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) * prodIm z
        = ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) * (prodIm z) ^ 2 := by ring
      _ ≤ ((Algebra.norm ℚ x : ℝ) ^ 2 * (FractionalIdeal.absNorm I : ℝ) ^ 2) * (prodIm z) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (FractionalIdeal.absNorm I : ℝ) ^ 2 * ((Algebra.norm ℚ x : ℝ) ^ 2 * (prodIm z) ^ 2) := by ring
      _ ≤ (FractionalIdeal.absNorm I : ℝ) ^ 2 *
            ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) :=
          mul_le_mul_of_nonneg_left hden_ge (sq_nonneg _)

end Lib.HilbertGalois
