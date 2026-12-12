module

public import Lib.HilbertModularForms.Silliman.Theta.AdelicSplitJoin
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite
import Mathlib.Tactic.TypeStar

/-!
# Partial Fourier Transform on `𝔸ᶠ^8`

Defines `partialFourier4` and `partialFourier4Inv` in the last 4 `H^4`-coordinates of
`Fin 8 → 𝔸ᶠ`, computes them on `boxIndicator`, proves `TestFn F 8` stability, and proves
Fourier inversion `partialFourier4Inv (partialFourier4 Ψ) = Ψ` and
`partialFourier4 (partialFourier4Inv Ψ) = Ψ` on `TestFn F 8`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

section PartialFourier

variable {F : Type} [Field F] [NumberField F]

/-- Partial Fourier transform in the last 4 `H^4`-coordinates (`u₂ ↦ z`). -/
def partialFourier4 (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ ∫ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F],
    (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) * Ψ (join8 (split8 x).1 u₂)
      ∂(muVec F 4)

/-- Inverse partial Fourier transform in the last 4 `H^4`-coordinates (`z ↦ u₂`). -/
def partialFourier4Inv (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
    partialFourier4 Ψ (join8 (split8 x).1 (-(split8 x).2))

theorem partialFourier4Inv_apply (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) (u₁ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    partialFourier4Inv Ψ (join8 u₁ u₂) =
      ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
        ∫ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (dot4 u₂ z) : ℂ) * Ψ (join8 u₁ z) ∂(muVec F 4) := by
  simp only [partialFourier4Inv, partialFourier4, split8_join8, dot4_neg_right, neg_neg, dot4_comm]

theorem partialFourier4_add {Ψ₁ Ψ₂ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (h₁ : Ψ₁ ∈ TestFn F 8) (h₂ : Ψ₂ ∈ TestFn F 8) :
    partialFourier4 (Ψ₁ + Ψ₂) = partialFourier4 Ψ₁ + partialFourier4 Ψ₂ := by
  refine funext fun x ↦ ?_
  have hint : ∀ Ψ ∈ TestFn F 8, Integrable (fun u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) * Ψ (join8 (split8 x).1 u₂))
      (muVec F 4) := fun Ψ hΨ ↦ by
    refine TestFn.integrable ?_
    have hs := join8_slice_mem_TestFn hΨ (split8 x).1
    rw [mem_TestFn_iff] at hs ⊢
    have hχ : IsLocallyConstant (fun u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦
        (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ)) :=
      isLocallyConstant_finiteAdeleAddChar.comp_continuous
        (Continuous.neg (by dsimp [dot4]; fun_prop))
    exact ⟨hχ.mul hs.1, hs.2.mul_left⟩
  simp only [partialFourier4, Pi.add_apply, mul_add]
  exact integral_add (hint Ψ₁ h₁) (hint Ψ₂ h₂)

theorem partialFourier4_smul (c : ℂ) (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    partialFourier4 (c • Ψ) = c • partialFourier4 Ψ := by
  refine funext fun x ↦ ?_
  simp only [partialFourier4, Pi.smul_apply, smul_eq_mul,
    show ∀ u₂, (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) *
        (c * Ψ (join8 (split8 x).1 u₂)) =
      c * ((finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) *
        Ψ (join8 (split8 x).1 u₂)) by intro u₂; ring]
  exact integral_const_mul c _

private theorem hasCompactSupport_finiteAdelicIdeal_indicator_sub
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : 𝔸ᶠ[𝓞 F, F]) :
    HasCompactSupport (fun y : 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ) (y - b)) := by
  let K : Set 𝔸ᶠ[𝓞 F, F] := (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x + b) '' (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F])
  have hKc : IsCompact K :=
    (Units.isCompact_finiteAdelicIdeal I).image (continuous_id.add continuous_const)
  refine HasCompactSupport.of_support_subset_isCompact hKc fun y hy ↦ ?_
  rw [Function.mem_support] at hy
  have hmem : y - b ∈ finiteAdelicIdeal I := by
    by_contra hnot
    exact hy (Set.indicator_of_notMem hnot _)
  exact ⟨y - b, hmem, sub_add_cancel y b⟩

private theorem circle_coe_prod {ι : Type*} (s : Finset ι) (g : ι → Circle) :
    ((∏ j ∈ s, g j : Circle) : ℂ) = ∏ j ∈ s, (g j : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, Circle.coe_mul, ih]

private def flipGL (F : Type) [Field F] [NumberField F] : GL (Fin 8) 𝔸ᶠ[𝓞 F, F] where
  val := Matrix.diagonal (fun i : Fin 8 ↦ if i.1 < 4 then (1 : 𝔸ᶠ[𝓞 F, F]) else -1)
  inv := Matrix.diagonal (fun i : Fin 8 ↦ if i.1 < 4 then (1 : 𝔸ᶠ[𝓞 F, F]) else -1)
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [hij]
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [hij]

private theorem flipGL_mulVec (F : Type) [Field F] [NumberField F] (x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) :
    (flipGL F).val.mulVec x = join8 (split8 x).1 (-(split8 x).2) := by
  refine funext fun i ↦ ?_
  simp only [flipGL, Matrix.mulVec_diagonal, join8, split8]
  split_ifs with h
  · rw [one_mul]; rfl
  · simp only [Pi.neg_apply, neg_mul, one_mul]
    congr 2; exact Fin.ext (by simp; omega)

private theorem join8_castAdd {α : Type*} (u₁ u₂ : Fin 4 → α) (j : Fin 4) :
    join8 u₁ u₂ (Fin.castAdd 4 j) = u₁ j := by
  simp [join8, Fin.castAdd]

private theorem join8_natAdd {α : Type*} (u₁ u₂ : Fin 4 → α) (j : Fin 4) :
    join8 u₁ u₂ (Fin.natAdd 4 j) = u₂ j := by
  simp [join8, Fin.natAdd]

private theorem boxIndicator_join8 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : Fin 8 → F)
    (u₁ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    boxIndicator I b (join8 u₁ u₂) =
      (∏ j : Fin 4, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
        (u₁ j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd 4 j)))) *
      (∏ j : Fin 4, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
        (u₂ j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd 4 j)))) := by
  rw [boxIndicator, Fin.prod_univ_add (a := 4) (b := 4)]
  refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ by rw [join8_castAdd])
    (Finset.prod_congr rfl fun j _ ↦ by rw [join8_natAdd])

theorem partialFourier4_boxIndicator (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : Fin 8 → F) :
    partialFourier4 (boxIndicator I b) =
      fun x ↦
        (∏ j : Fin 4, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
          ((split8 x).1 j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd 4 j)))) *
        (∏ j : Fin 4, finiteAdeleFourier F
          (fun y ↦ (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator 1
            (y - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd 4 j))))
          ((split8 x).2 j)) := by
  refine funext fun x ↦ ?_
  let f₁ : ℂ := ∏ j : Fin 4, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
    ((split8 x).1 j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd 4 j)))
  have hchar : ∀ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) =
        ∏ j : Fin 4, (finiteAdeleAddChar F (-(u₂ j * (split8 x).2 j)) : ℂ) := fun u₂ ↦ by
    dsimp [dot4]; rw [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, circle_coe_prod]
  let g : Fin 4 → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j y ↦
    (finiteAdeleAddChar F (-(y * (split8 x).2 j)) : ℂ) *
      (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
        (y - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd 4 j)))
  have hfun : (fun u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (-(dot4 u₂ (split8 x).2)) : ℂ) *
        boxIndicator I b (join8 (split8 x).1 u₂)) =
      fun u₂ ↦ f₁ * ∏ j : Fin 4, g j (u₂ j) := by
    refine funext fun u₂ ↦ ?_
    rw [hchar u₂, boxIndicator_join8 I b (split8 x).1 u₂, mul_left_comm _ f₁,
      ← Finset.prod_mul_distrib]
  dsimp [partialFourier4]
  rw [hfun, integral_const_mul, integral_muVec_pi_mul g]
  · refine congrArg (f₁ * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
    simp only [g, finiteAdeleFourier_apply, Circle.smul_def, smul_eq_mul]
  · intro j
    have hloc : IsLocallyConstant (g j) :=
      (isLocallyConstant_finiteAdeleAddChar.comp_continuous
        (Continuous.neg (continuous_id.mul continuous_const))).mul
        (isLocallyConstant_finiteAdelicIdeal_indicator I _)
    have hcs : HasCompactSupport (g j) :=
      (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _).mul_left
    exact hloc.continuous.integrable_of_hasCompactSupport hcs

private theorem prod4_mem_TestFn {f : Fin 4 → 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hloc : ∀ j, IsLocallyConstant (f j)) (hcs : ∀ j, HasCompactSupport (f j)) :
    (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j : Fin 4, f j (u j)) ∈ TestFn F 4 := by
  rw [mem_TestFn_iff]
  refine ⟨?_, ?_⟩
  · have h : ∀ s : Finset (Fin 4),
        IsLocallyConstant (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j ∈ s, f j (u j)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [show (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j ∈ ∅, f j (u j)) = fun _ ↦ (1 : ℂ) from
          funext fun _ ↦ Finset.prod_empty]
        exact IsLocallyConstant.const 1
      | @insert a s ha ih =>
        have ha' : IsLocallyConstant (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ f a (u a)) :=
          (hloc a).comp_continuous (continuous_apply a)
        have hmul : (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j ∈ insert a s, f j (u j)) =
            (fun u ↦ f a (u a)) * (fun u ↦ ∏ j ∈ s, f j (u j)) := by
          funext u; exact Finset.prod_insert ha
        rw [hmul]
        exact ha'.mul ih
    exact h Finset.univ
  · let K : Set (Fin 4 → 𝔸ᶠ[𝓞 F, F]) := Set.univ.pi fun j ↦ tsupport (f j)
    have hKc : IsCompact K := isCompact_univ_pi fun j ↦ (hcs j).isCompact
    refine HasCompactSupport.of_support_subset_isCompact hKc fun u hu j _ ↦ ?_
    rw [Function.mem_support] at hu
    refine subset_tsupport (f j) (Function.mem_support.mpr fun h0 ↦ hu ?_)
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0

theorem partialFourier4_mem_TestFn {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8) :
    partialFourier4 Ψ ∈ TestFn F 8 := by
  classical
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΨ
  have hΨeq : Ψ = ∑ b ∈ s, c b • boxIndicator I b := funext fun x ↦ by
    simp [hc x]
  rw [hΨeq]
  clear hc hΨeq hΨ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change partialFourier4 0 ∈ TestFn F 8
    have h0 : partialFourier4 (F := F) 0 = 0 := by funext x; simp [partialFourier4]
    rw [h0]; exact (TestFn F 8).zero_mem
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, partialFourier4_add
      ((TestFn F 8).smul_mem _ (boxIndicator_mem_TestFn I b))
      ((TestFn F 8).sum_mem fun b' _ ↦ (TestFn F 8).smul_mem _ (boxIndicator_mem_TestFn I b'))]
    refine (TestFn F 8).add_mem ?_ ih
    rw [partialFourier4_smul]
    refine (TestFn F 8).smul_mem _ ?_
    rw [partialFourier4_boxIndicator]
    refine mul_split8_mem_TestFn
      (prod4_mem_TestFn (F := F) (fun j ↦ isLocallyConstant_finiteAdelicIdeal_indicator I _)
        (fun j ↦ hasCompactSupport_finiteAdelicIdeal_indicator_sub I _))
      (prod4_mem_TestFn (F := F)
        (fun j ↦ isLocallyConstant_finiteAdeleFourier
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _))
        (fun j ↦ hasCompactSupport_finiteAdeleFourier
          (isLocallyConstant_finiteAdelicIdeal_indicator I _)
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _)))

theorem partialFourier4Inv_mem_TestFn {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8) :
    partialFourier4Inv Ψ ∈ TestFn F 8 := by
  have hpf := TestFn_precomp_GL (flipGL F) (partialFourier4_mem_TestFn hΨ)
  have heq : partialFourier4Inv Ψ =
      ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) •
        (fun x ↦ partialFourier4 Ψ ((flipGL F).val.mulVec x)) := by
    funext x; simp [partialFourier4Inv, flipGL_mulVec F x]
  rw [heq]
  exact (TestFn F 8).smul_mem _ hpf

private theorem partialFourier4Inv_partialFourier4_box (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (b : Fin 8 → F) :
    partialFourier4Inv (partialFourier4 (boxIndicator I b)) = boxIndicator I b := by
  refine funext fun x ↦ ?_
  rw [← join8_split8 x, partialFourier4Inv_apply]
  simp_rw [partialFourier4_boxIndicator, split8_join8]
  let f₁ : ℂ := ∏ j : Fin 4, (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
    ((split8 x).1 j - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.castAdd 4 j)))
  let g : Fin 4 → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j y ↦
    (finiteAdelicIdeal I : Set 𝔸ᶠ[𝓞 F, F]).indicator (1 : 𝔸ᶠ[𝓞 F, F] → ℂ)
      (y - algebraMap F 𝔸ᶠ[𝓞 F, F] (b (Fin.natAdd 4 j)))
  let h_integrand : Fin 4 → 𝔸ᶠ[𝓞 F, F] → ℂ := fun j zj ↦
    (finiteAdeleAddChar F (-(zj * (-(split8 x).2 j))) : ℂ) * finiteAdeleFourier F (g j) zj
  have hchar : ∀ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      (finiteAdeleAddChar F (dot4 (split8 x).2 z) : ℂ) =
        ∏ j : Fin 4, (finiteAdeleAddChar F (-(z j * (-(split8 x).2 j))) : ℂ) := fun z ↦ by
    dsimp [dot4]; simp_rw [mul_neg, neg_neg, mul_comm (z _)]
    rw [AddChar.map_sum_eq_prod, circle_coe_prod]
  have hfun : (fun z : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦
      (finiteAdeleAddChar F (dot4 (split8 x).2 z) : ℂ) *
        (f₁ * ∏ j : Fin 4, finiteAdeleFourier F (g j) (z j))) =
      fun z ↦ f₁ * ∏ j : Fin 4, h_integrand j (z j) := by
    refine funext fun z ↦ ?_
    rw [hchar z, mul_left_comm _ f₁, ← Finset.prod_mul_distrib]
  rw [hfun, integral_const_mul, integral_muVec_pi_mul h_integrand]
  · let dF : ℝ := |(NumberField.discr F : ℝ)|
    have hinv : ∀ j : Fin 4,
        (∫ zj : 𝔸ᶠ[𝓞 F, F], h_integrand j zj ∂(finiteAdeleHaar F)) =
          (dF : ℂ) * g j ((split8 x).2 j) := fun j ↦ by
      have hff : finiteAdeleFourier F (finiteAdeleFourier F (g j)) (-(split8 x).2 j) =
          dF • g j (-(-(split8 x).2 j)) :=
        finiteAdeleFourier_finiteAdeleFourier
          (isLocallyConstant_finiteAdelicIdeal_indicator I _)
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _) (-(split8 x).2 j)
      rw [finiteAdeleFourier_apply, Complex.real_smul, neg_neg] at hff
      simpa only [h_integrand, Circle.smul_def, smul_eq_mul] using hff
    simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hd_ne : dF ≠ 0 :=
      abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
    have hd_cancel : ((dF ^ 4 : ℝ)⁻¹ : ℂ) *
        (f₁ * ((dF : ℂ) ^ 4 * ∏ j : Fin 4, g j ((split8 x).2 j))) =
        f₁ * ∏ j : Fin 4, g j ((split8 x).2 j) := by
      have hc : ((dF ^ 4 : ℝ)⁻¹ : ℂ) * ((dF : ℂ) ^ 4) = 1 := by
        rw [Complex.ofReal_pow, inv_mul_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hd_ne))]
      calc _ = (((dF ^ 4 : ℝ)⁻¹ : ℂ) * ((dF : ℂ) ^ 4)) *
            (f₁ * ∏ j : Fin 4, g j ((split8 x).2 j)) := by ring
        _ = _ := by rw [hc, one_mul]
    rw [hd_cancel]
    exact (boxIndicator_join8 I b (split8 x).1 (split8 x).2).symm
  · intro j
    have hloc : IsLocallyConstant (h_integrand j) :=
      (isLocallyConstant_finiteAdeleAddChar.comp_continuous
        (Continuous.neg (continuous_id.mul continuous_const))).mul
        (isLocallyConstant_finiteAdeleFourier
          (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _))
    have hcs : HasCompactSupport (h_integrand j) :=
      (hasCompactSupport_finiteAdeleFourier
        (isLocallyConstant_finiteAdelicIdeal_indicator I _)
        (hasCompactSupport_finiteAdelicIdeal_indicator_sub I _)).mul_left
    exact hloc.continuous.integrable_of_hasCompactSupport hcs

private theorem partialFourier4Inv_add {Ψ₁ Ψ₂ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (h₁ : Ψ₁ ∈ TestFn F 8) (h₂ : Ψ₂ ∈ TestFn F 8) :
    partialFourier4Inv (Ψ₁ + Ψ₂) = partialFourier4Inv Ψ₁ + partialFourier4Inv Ψ₂ := by
  funext x
  simp only [partialFourier4Inv, partialFourier4_add h₁ h₂, Pi.add_apply, mul_add]

private theorem partialFourier4Inv_smul (c : ℂ) (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    partialFourier4Inv (c • Ψ) = c • partialFourier4Inv Ψ := by
  funext x
  simp only [partialFourier4Inv, partialFourier4_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ c _

theorem partialFourier4Inv_partialFourier4 {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8) :
    partialFourier4Inv (partialFourier4 Ψ) = Ψ := by
  classical
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΨ
  have hΨeq : Ψ = ∑ b ∈ s, c b • boxIndicator I b := funext fun x ↦ by simp [hc x]
  rw [hΨeq]
  clear hc hΨeq hΨ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    funext x; simp [partialFourier4Inv, partialFourier4]
  | @insert b s hb ih =>
    have hmem_s : ∑ b' ∈ s, c b' • boxIndicator I b' ∈ TestFn F 8 :=
      (TestFn F 8).sum_mem fun b' _ ↦ (TestFn F 8).smul_mem _ (boxIndicator_mem_TestFn I b')
    have hmem_b : c b • boxIndicator I b ∈ TestFn F 8 :=
      (TestFn F 8).smul_mem _ (boxIndicator_mem_TestFn I b)
    rw [Finset.sum_insert hb, partialFourier4_add hmem_b hmem_s,
      partialFourier4Inv_add (partialFourier4_mem_TestFn hmem_b)
        (partialFourier4_mem_TestFn hmem_s),
      partialFourier4_smul, partialFourier4Inv_smul, partialFourier4Inv_partialFourier4_box, ih]

theorem partialFourier4_partialFourier4Inv {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8) :
    partialFourier4 (partialFourier4Inv Ψ) = Ψ := by
  let Ψ' : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ := fun x ↦ Ψ ((flipGL F).val.mulVec x)
  have hΨ' : Ψ' ∈ TestFn F 8 := TestFn_precomp_GL (flipGL F) hΨ
  refine funext fun x ↦ ?_
  have hpf' : ∀ u₁ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      partialFourier4 Ψ' (join8 u₁ z) = partialFourier4 Ψ (join8 u₁ (-z)) := fun u₁ z ↦ by
    dsimp [partialFourier4, Ψ']
    rw [split8_join8, ← distribHaarChar_neg_one 4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ ↦ ?_)
    simp [flipGL_mulVec, dot4_neg_left, dot4_neg_right, neg_neg]
  have hstep1 : ∀ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      partialFourier4Inv Ψ (join8 (split8 x).1 z) =
        ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
          partialFourier4 Ψ' (join8 (split8 x).1 z) := fun z ↦ by
    rw [partialFourier4Inv, split8_join8, hpf']
  have h1 : partialFourier4 (partialFourier4Inv Ψ) x =
      ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
        ∫ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(dot4 z (split8 x).2)) : ℂ) *
            partialFourier4 Ψ' (join8 (split8 x).1 z) ∂(muVec F 4) := by
    rw [partialFourier4, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [hstep1 z]; ring
  have h2 : partialFourier4Inv (partialFourier4 Ψ') (join8 (split8 x).1 (-(split8 x).2)) =
      ((|(NumberField.discr F : ℝ)| ^ 4 : ℝ)⁻¹ : ℂ) *
        ∫ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
          (finiteAdeleAddChar F (-(dot4 z (split8 x).2)) : ℂ) *
            partialFourier4 Ψ' (join8 (split8 x).1 z) ∂(muVec F 4) := by
    rw [partialFourier4Inv_apply]
    simp_rw [dot4_neg_left, dot4_comm (split8 x).2]
  rw [h1, ← h2, partialFourier4Inv_partialFourier4 hΨ']
  simp [Ψ', flipGL_mulVec]

end PartialFourier

end Lib.HilbertModularForms.Silliman.Theta
