module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.AdelicSplitJoin
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite
import Lib.HilbertModularForms.Silliman.Theta.AdelicSplitJoin
import Mathlib.Tactic.TypeStar

/-!
# Partial Fourier Transform on `𝔸ᶠ^{m+m}`

Defines `partialFourier m` and `partialFourierInv m` in the last `m` `H^m`-coordinates of
`Fin (m + m) → 𝔸ᶠ`, computes them on `boxIndicator`, proves `TestFn F (m + m)` stability, and
proves Fourier inversion `partialFourierInv m (partialFourier m Ψ) = Ψ` and
`partialFourier m (partialFourierInv m Ψ) = Ψ` on `TestFn F (m + m)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn mem_TestFn_iff boxIndicator
  isLocallyConstant_finiteAdelicIdeal_indicator boxIndicator_mem_TestFn exists_eq_sum_boxIndicator
  TestFn_precomp_GL isLocallyConstant_finiteAdeleAddChar muVec TestFn.integrable
  integral_muVec_pi_mul distribHaarChar_neg_one)

section PartialFourier

variable {F : Type} [Field F] [NumberField F]

/-- Partial Fourier transform in the last `m` `H^m`-coordinates (`u₂ ↦ z`). -/
def partialFourier (m : ℕ) (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ ∫ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F],
    (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) * Ψ (Fin.append (splitVec x).1 u₂)
      ∂(muVec F m)

/-- Inverse partial Fourier transform in the last `m` `H^m`-coordinates (`z ↦ u₂`). -/
def partialFourierInv (m : ℕ) (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
    partialFourier m Ψ (Fin.append (splitVec x).1 (-(splitVec x).2))

theorem partialFourierInv_apply {m : ℕ} (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ)
    (u₁ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    partialFourierInv m Ψ (Fin.append u₁ u₂) =
      ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
        ∫ z : Fin m → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (dotVec u₂ z) : ℂ) * Ψ (Fin.append u₁ z) ∂(muVec F m) := by
  simp only [partialFourierInv, partialFourier, splitVec_append, dotVec_neg_right, neg_neg,
    dotVec_comm]

theorem partialFourier_add {m : ℕ} {Ψ₁ Ψ₂ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (h₁ : Ψ₁ ∈ TestFn F (m + m)) (h₂ : Ψ₂ ∈ TestFn F (m + m)) :
    partialFourier m (Ψ₁ + Ψ₂) = partialFourier m Ψ₁ + partialFourier m Ψ₂ := by
  refine funext fun x ↦ ?_
  have hint : ∀ Ψ ∈ TestFn F (m + m), Integrable (fun u₂ : Fin m → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) * Ψ (Fin.append (splitVec x).1 u₂))
      (muVec F m) := fun Ψ hΨ ↦ by
    refine TestFn.integrable ?_
    have hs := append_slice_mem_TestFn hΨ (splitVec x).1
    rw [mem_TestFn_iff] at hs ⊢
    have hχ : IsLocallyConstant (fun u₂ : Fin m → 𝔸ᶠ[𝓞 F, F] ↦
        (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ)) :=
      isLocallyConstant_finiteAdeleAddChar.comp_continuous
        (Continuous.neg (by dsimp [dotVec]; fun_prop))
    exact ⟨hχ.mul hs.1, hs.2.mul_left⟩
  simp only [partialFourier, Pi.add_apply, mul_add]
  exact integral_add (hint Ψ₁ h₁) (hint Ψ₂ h₂)

theorem partialFourier_smul {m : ℕ} (c : ℂ) (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    partialFourier m (c • Ψ) = c • partialFourier m Ψ := by
  refine funext fun x ↦ ?_
  simp only [partialFourier, Pi.smul_apply, smul_eq_mul,
    show ∀ u₂, (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) *
        (c * Ψ (Fin.append (splitVec x).1 u₂)) =
      c * ((finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) *
        Ψ (Fin.append (splitVec x).1 u₂)) by intro u₂; ring]
  exact integral_const_mul c _

private theorem hasCompactSupport_finiteAdelicIdeal_indicator_sub
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : 𝔸ᶠ[𝓞 F, F]) :
    HasCompactSupport (fun y : 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (y - b)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((Units.isCompact_finiteAdelicIdeal I).image (continuous_id.add continuous_const))
    fun y hy ↦ ⟨y - b, by_contra fun h ↦ hy (Set.indicator_of_notMem h _), sub_add_cancel y b⟩

private theorem circle_coe_prod {ι : Type*} (s : Finset ι) (g : ι → Circle) :
    ((∏ j ∈ s, g j : Circle) : ℂ) = ∏ j ∈ s, (g j : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]

private def flipGL (m : ℕ) (F : Type) [Field F] [NumberField F] : GL (Fin (m + m)) 𝔸ᶠ[𝓞 F, F] :=
  let d : Fin (m + m) → 𝔸ᶠ[𝓞 F, F] := Fin.append (fun _ ↦ 1) (fun _ ↦ -1)
  have hd : ∀ i, d i * d i = 1 :=
    Fin.addCases (fun j ↦ by simp only [d, Fin.append_left, mul_one])
      (fun j ↦ by simp only [d, Fin.append_right, neg_mul, one_mul, neg_neg])
  have hmul : Matrix.diagonal d * Matrix.diagonal d = 1 := Matrix.ext fun i j ↦ by
    simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp [hd]
    · simp [hij]
  ⟨Matrix.diagonal d, Matrix.diagonal d, hmul, hmul⟩

private theorem flipGL_mulVec (m : ℕ) (F : Type) [Field F] [NumberField F]
    (x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :
    (flipGL m F).val.mulVec x = Fin.append (splitVec x).1 (-(splitVec x).2) := by
  refine funext <| Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_)
  · simp only [flipGL, Matrix.mulVec_diagonal, Fin.append_left, one_mul, splitVec]
  · simp only [flipGL, Matrix.mulVec_diagonal, Fin.append_right, neg_mul, one_mul, Pi.neg_apply,
      splitVec]

theorem partialFourier_boxIndicator {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (b : Fin (m + m) → F) :
    partialFourier m (boxIndicator I b) =
      fun x ↦
        (∏ j : Fin m, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          ((splitVec x).1 j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd m j)))) *
        (∏ j : Fin m, finiteAdeleFourier F
          (fun y ↦ (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator 1
            (y - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd m j))))
          ((splitVec x).2 j)) := by
  refine funext fun x ↦ ?_
  let f₁ : ℂ := ∏ j : Fin m, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator
    (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((splitVec x).1 j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd m j)))
  have hsplit_box : ∀ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F],
      boxIndicator I b (Fin.append (splitVec x).1 u₂) =
        f₁ * ∏ j : Fin m, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          (u₂ j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd m j))) := fun u₂ ↦ by
    dsimp [boxIndicator, f₁]
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.append_left]
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.append_right]
  have hchar : ∀ u₂ : Fin m → 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) =
        ∏ j : Fin m, (finiteAdeleAddChar F (-(u₂ j * (splitVec x).2 j)) : ℂ) := fun u₂ ↦ by
    dsimp [dotVec]; rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, circle_coe_prod]
  let g : Fin m → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j y ↦
    (finiteAdeleAddChar F (-(y * (splitVec x).2 j)) : ℂ) *
      (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
        (y - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd m j)))
  have hfun : (fun u₂ : Fin m → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(dotVec u₂ (splitVec x).2)) : ℂ) *
        boxIndicator I b (Fin.append (splitVec x).1 u₂)) =
      fun u₂ ↦ f₁ * ∏ j : Fin m, g j (u₂ j) := by
    refine funext fun u₂ ↦ ?_
    rw [hchar u₂, hsplit_box u₂, mul_left_comm _ f₁, ← Finset.prod_mul_distrib]
  dsimp [partialFourier]
  rw [hfun, integral_const_mul, integral_muVec_pi_mul g]
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [g, finiteAdeleFourier_apply, Circle.smul_def]
  · intro j
    have hloc : IsLocallyConstant (g j) :=
      (Theta.isLocallyConstant_finiteAdeleAddChar.comp_continuous
        (Continuous.neg (continuous_id.mul continuous_const))).mul
        (isLocallyConstant_finiteAdelicIdeal_indicator I _)
    have hcs : HasCompactSupport (g j) :=
      (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _).mul_left
    exact hloc.continuous.integrable_of_hasCompactSupport hcs

private theorem prodVec_mem_TestFn {m : ℕ} {f : Fin m → 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hloc : ∀ j, IsLocallyConstant (f j)) (hcs : ∀ j, HasCompactSupport (f j)) :
    (fun u : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j : Fin m, f j (u j)) ∈ TestFn F m := by
  rw [mem_TestFn_iff]
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun j ↦ (hcs j).isCompact) fun u hu j _ ↦
      subset_tsupport (f j) (Function.mem_support.mpr fun h0 ↦
        hu (Finset.prod_eq_zero (Finset.mem_univ j) h0))⟩
  have h : ∀ s : Finset (Fin m),
      IsLocallyConstant (fun u : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j ∈ s, f j (u j)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact IsLocallyConstant.const (1 : ℂ)
    | @insert a s ha ih =>
      have hmul : (fun u : Fin m → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j ∈ insert a s, f j (u j)) =
          (fun u ↦ f a (u a)) * (fun u ↦ ∏ j ∈ s, f j (u j)) := funext fun u ↦ Finset.prod_insert ha
      rw [hmul]; exact ((hloc a).comp_continuous (continuous_apply a)).mul ih
  exact h Finset.univ

theorem partialFourier_mem_TestFn {m : ℕ} {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΨ : Ψ ∈ TestFn F (m + m)) :
    partialFourier m Ψ ∈ TestFn F (m + m) := by
  classical
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΨ
  have hΨeq : Ψ = ∑ b ∈ s, c b • boxIndicator I b := funext fun x ↦ by simp [hc x]
  rw [hΨeq]
  clear hc hΨeq hΨ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change partialFourier m 0 ∈ TestFn F (m + m)
    have h0 : partialFourier (F := F) m 0 = 0 := by funext x; simp [partialFourier]
    rw [h0]; exact (TestFn F (m + m)).zero_mem
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, partialFourier_add
      ((TestFn F (m + m)).smul_mem _ (boxIndicator_mem_TestFn I b))
      ((TestFn F (m + m)).sum_mem fun b' _ ↦
        (TestFn F (m + m)).smul_mem _ (boxIndicator_mem_TestFn I b'))]
    refine (TestFn F (m + m)).add_mem ?_ ih
    rw [partialFourier_smul]
    refine (TestFn F (m + m)).smul_mem _ ?_
    rw [partialFourier_boxIndicator]
    refine mul_splitVec_mem_TestFn
      (prodVec_mem_TestFn (F := F) (fun j ↦ isLocallyConstant_finiteAdelicIdeal_indicator I _)
        (fun j ↦ hasCompactSupport_finiteAdelicIdeal_indicator_sub I _))
      (prodVec_mem_TestFn (F := F)
        (fun j ↦ isLocallyConstant_finiteAdeleFourier
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _))
        (fun j ↦ hasCompactSupport_finiteAdeleFourier
          (isLocallyConstant_finiteAdelicIdeal_indicator I _)
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _)))

theorem partialFourierInv_mem_TestFn {m : ℕ} {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΨ : Ψ ∈ TestFn F (m + m)) :
    partialFourierInv m Ψ ∈ TestFn F (m + m) := by
  have hpf := TestFn_precomp_GL (flipGL m F) (partialFourier_mem_TestFn hΨ)
  have heq : partialFourierInv m Ψ =
      ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) •
        (fun x ↦ partialFourier m Ψ ((flipGL m F).val.mulVec x)) := by
    funext x; simp [partialFourierInv, flipGL_mulVec m F x]
  rw [heq]
  exact (TestFn F (m + m)).smul_mem _ hpf

private theorem partialFourierInv_partialFourier_box {m : ℕ} (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (b : Fin (m + m) → F) :
    partialFourierInv m (partialFourier m (boxIndicator I b)) = boxIndicator I b := by
  refine funext fun x ↦ ?_
  rw [← append_splitVec x, partialFourierInv_apply]
  simp_rw [partialFourier_boxIndicator, splitVec_append]
  let f₁ : ℂ := ∏ j : Fin m, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator
    (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) ((splitVec x).1 j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd m j)))
  let g : Fin m → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j y ↦
    (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
      (y - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd m j)))
  let h_integrand : Fin m → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j zj ↦
    (finiteAdeleAddChar F (-(zj * (-(splitVec x).2 j))) : ℂ) * finiteAdeleFourier F (g j) zj
  have hchar : ∀ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (dotVec (splitVec x).2 z) : ℂ) =
        ∏ j : Fin m, (finiteAdeleAddChar F (-(z j * (-(splitVec x).2 j))) : ℂ) := fun z ↦ by
    dsimp [dotVec]; simp_rw [mul_neg, neg_neg, mul_comm (z _)]
    rw [AddChar.map_sum_eq_prod, circle_coe_prod]
  have hfun : (fun z : Fin m → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (dotVec (splitVec x).2 z) : ℂ) *
        (f₁ * ∏ j : Fin m, finiteAdeleFourier F (g j) (z j))) =
      fun z ↦ f₁ * ∏ j : Fin m, h_integrand j (z j) := by
    refine funext fun z ↦ ?_
    rw [hchar z, mul_left_comm _ f₁, ← Finset.prod_mul_distrib]
  rw [hfun, integral_const_mul, integral_muVec_pi_mul h_integrand]
  · let dF : ℝ := |(NumberField.discr F : ℝ)|
    have hinv : ∀ j : Fin m,
        (∫ zj : 𝔸ᶠ[𝓞 F, F], h_integrand j zj ∂(finiteAdeleHaar F)) =
          (dF : ℂ) * g j ((splitVec x).2 j) := fun j ↦ by
      have hff : finiteAdeleFourier F (finiteAdeleFourier F (g j)) (-(splitVec x).2 j) =
          dF • g j (-(-(splitVec x).2 j)) :=
        finiteAdeleFourier_finiteAdeleFourier
          (isLocallyConstant_finiteAdelicIdeal_indicator I _)
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _) (-(splitVec x).2 j)
      simpa [h_integrand, finiteAdeleFourier_apply, Circle.smul_def, Complex.real_smul,
        neg_neg] using hff
    simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hd_ne : dF ≠ 0 :=
      abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
    have hd_cancel : ((dF ^ m : ℝ)⁻¹ : ℂ) *
        (f₁ * ((dF : ℂ) ^ m * ∏ j : Fin m, g j ((splitVec x).2 j))) =
        f₁ * ∏ j : Fin m, g j ((splitVec x).2 j) := by
      have hc : ((dF ^ m : ℝ)⁻¹ : ℂ) * ((dF : ℂ) ^ m) = 1 := by
        rw [Complex.ofReal_pow, inv_mul_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hd_ne))]
      calc _ = (((dF ^ m : ℝ)⁻¹ : ℂ) * ((dF : ℂ) ^ m)) *
            (f₁ * ∏ j : Fin m, g j ((splitVec x).2 j)) := by ring
        _ = _ := by rw [hc, one_mul]
    rw [hd_cancel]
    dsimp [f₁, g, boxIndicator]
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.append_left]
    · exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.append_right]
  · intro j
    have hloc : IsLocallyConstant (h_integrand j) :=
      (Theta.isLocallyConstant_finiteAdeleAddChar.comp_continuous
        (Continuous.neg (continuous_id.mul continuous_const))).mul
        (isLocallyConstant_finiteAdeleFourier (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _))
    have hcs : HasCompactSupport (h_integrand j) :=
      (hasCompactSupport_finiteAdeleFourier
        (isLocallyConstant_finiteAdelicIdeal_indicator I _)
        (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _)).mul_left
    exact hloc.continuous.integrable_of_hasCompactSupport hcs

theorem partialFourierInv_partialFourier {m : ℕ} {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΨ : Ψ ∈ TestFn F (m + m)) :
    partialFourierInv m (partialFourier m Ψ) = Ψ := by
  classical
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΨ
  have hΨeq : Ψ = ∑ b ∈ s, c b • boxIndicator I b := funext fun x ↦ by simp [hc x]
  rw [hΨeq]
  clear hc hΨeq hΨ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    funext x; simp [partialFourierInv, partialFourier]
  | @insert b s hb ih =>
    have hmem_s : ∑ b' ∈ s, c b' • boxIndicator I b' ∈ TestFn F (m + m) :=
      (TestFn F (m + m)).sum_mem fun b' _ ↦
        (TestFn F (m + m)).smul_mem _ (boxIndicator_mem_TestFn I b')
    have hmem_b : c b • boxIndicator I b ∈ TestFn F (m + m) :=
      (TestFn F (m + m)).smul_mem _ (boxIndicator_mem_TestFn I b)
    rw [Finset.sum_insert hb, partialFourier_add hmem_b hmem_s]
    have hpf_b : partialFourier m (c b • boxIndicator I b) ∈ TestFn F (m + m) :=
      partialFourier_mem_TestFn hmem_b
    have hpf_s : partialFourier m (∑ b' ∈ s, c b' • boxIndicator I b') ∈ TestFn F (m + m) :=
      partialFourier_mem_TestFn hmem_s
    have hinv_add : partialFourierInv m (partialFourier m (c b • boxIndicator I b) +
          partialFourier m (∑ b' ∈ s, c b' • boxIndicator I b')) =
        partialFourierInv m (partialFourier m (c b • boxIndicator I b)) +
          partialFourierInv m (partialFourier m (∑ b' ∈ s, c b' • boxIndicator I b')) := by
      funext x
      simp only [partialFourierInv, partialFourier_add hpf_b hpf_s, Pi.add_apply, mul_add]
    rw [hinv_add, ih]
    congr 1
    funext x
    simp only [partialFourierInv, partialFourier_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm _ (c b), mul_assoc]
    congr 1
    exact congrFun (partialFourierInv_partialFourier_box I b) x

theorem partialFourier_partialFourierInv {m : ℕ} {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hΨ : Ψ ∈ TestFn F (m + m)) :
    partialFourier m (partialFourierInv m Ψ) = Ψ := by
  let Ψ' : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ := fun x ↦ Ψ ((flipGL m F).val.mulVec x)
  have hΨ' : Ψ' ∈ TestFn F (m + m) := TestFn_precomp_GL (flipGL m F) hΨ
  refine funext fun x ↦ ?_
  have hpf' : ∀ u₁ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      partialFourier m Ψ' (Fin.append u₁ z) = partialFourier m Ψ (Fin.append u₁ (-z)) :=
    fun u₁ z ↦ by
      dsimp [partialFourier, Ψ']
      rw [splitVec_append, ← distribHaarChar_neg_one m]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ ↦ ?_)
      simp [flipGL_mulVec, dotVec_neg_left, dotVec_neg_right, neg_neg]
  have hstep1 : ∀ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      partialFourierInv m Ψ (Fin.append (splitVec x).1 z) =
        ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
          partialFourier m Ψ' (Fin.append (splitVec x).1 z) := fun z ↦ by
    rw [partialFourierInv, splitVec_append, hpf']
  have h1 : partialFourier m (partialFourierInv m Ψ) x =
      ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
        ∫ z : Fin m → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(dotVec z (splitVec x).2)) : ℂ) *
            partialFourier m Ψ' (Fin.append (splitVec x).1 z) ∂(muVec F m) := by
    rw [partialFourier, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [hstep1 z]; ring
  have h2 : partialFourierInv m (partialFourier m Ψ')
        (Fin.append (splitVec x).1 (-(splitVec x).2)) =
      ((|(NumberField.discr F : ℝ)| ^ m : ℝ)⁻¹ : ℂ) *
        ∫ z : Fin m → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(dotVec z (splitVec x).2)) : ℂ) *
            partialFourier m Ψ' (Fin.append (splitVec x).1 z) ∂(muVec F m) := by
    rw [partialFourierInv_apply]
    simp_rw [dotVec_neg_left, dotVec_comm (splitVec x).2]
  rw [h1, ← h2, partialFourierInv_partialFourier hΨ']
  simp [Ψ', flipGL_mulVec]

end PartialFourier

end Lib.HilbertModularForms.Silliman.ThetaGeneric
