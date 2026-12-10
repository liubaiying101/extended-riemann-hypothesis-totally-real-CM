module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Mathlib.Tactic.TypeStar

/-!
# Identity theorem on the Hilbert upper half-space

`IsHolomorphic` functions on `ℍ^F` are separately holomorphic, so the one-variable identity theorem
propagates vanishing on an open box to all of `ℍ^F`.

* `Lib.HilbertGalois.eq_zero_of_differentiableOn_halfSpace_of_box`: a function holomorphic on
  `{z | ∀ w, 0 < (z w).im} ⊆ ι → ℂ` vanishing on an open box vanishes identically.
* `Lib.HilbertGalois.IsHolomorphic.eq_zero_of_mul_eq_zero`: if `f * g = 0` on `ℍ^F` with `f, g`
  holomorphic and `f z₀ ≠ 0` for some `z₀`, then `g = 0`.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Topology

namespace Lib.HilbertGalois

/-- A function holomorphic on the product of upper half-planes in `ι → ℂ` which vanishes on an open
box `∏ V w` (meeting the product of half-planes at `z₀`) vanishes on the whole product. -/
theorem eq_zero_of_differentiableOn_halfSpace_of_box {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (ι → ℂ) → ℂ} (hG : DifferentiableOn ℂ G {z | ∀ w, 0 < (z w).im})
    {V : ι → Set ℂ} (hV : ∀ w, IsOpen (V w)) {z₀ : ι → ℂ} (hz₀ : ∀ w, 0 < (z₀ w).im)
    (hz₀V : ∀ w, z₀ w ∈ V w)
    (hzero : ∀ z : ι → ℂ, (∀ w, 0 < (z w).im) → (∀ w, z w ∈ V w) → G z = 0)
    (z : ι → ℂ) (hz : ∀ w, 0 < (z w).im) : G z = 0 := by
  have key : ∀ S : Finset ι, ∀ z : ι → ℂ, (∀ w, 0 < (z w).im) → (∀ w, w ∉ S → z w ∈ V w) →
      G z = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun z hz hzV ↦ hzero z hz fun w ↦ hzV w (Finset.notMem_empty w)
    | insert a S _ ih =>
      intro z hz hzV
      let H : Set ℂ := {t | 0 < t.im}
      have hHopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
      have hHconn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
      have hupd (t : ℂ) (ht : t ∈ H) : ∀ w, 0 < (Function.update z a t w).im := fun w ↦ by
        by_cases hw : w = a
        · subst hw; rw [Function.update_self]; exact ht
        · rw [Function.update_of_ne hw]; exact hz w
      have hdiff_upd : Differentiable ℂ (fun t : ℂ ↦ Function.update z a t) :=
        differentiable_pi.mpr fun w ↦ by
          by_cases hw : w = a
          · subst hw; simp
          · simp [Function.update_of_ne hw]
      have hh : DifferentiableOn ℂ (fun t : ℂ ↦ G (Function.update z a t)) H :=
        hG.comp hdiff_upd.differentiableOn fun t ht ↦ hupd t ht
      have hev : (fun t : ℂ ↦ G (Function.update z a t)) =ᶠ[𝓝 (z₀ a)] 0 := by
        filter_upwards [(hV a).mem_nhds (hz₀V a), hHopen.mem_nhds (hz₀ a)] with t htV htH
        refine ih _ (hupd t htH) fun w hw ↦ ?_
        by_cases hwa : w = a
        · subst hwa; simpa using htV
        · simpa [Function.update_of_ne hwa] using
            hzV w (by simpa [Finset.mem_insert, hwa] using hw)
      have h0 := (hh.analyticOnNhd hHopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hHconn (hz₀ a) hev (hz a)
      simpa using h0
  exact key Finset.univ z hz fun w hw ↦ absurd (Finset.mem_univ w) hw

variable {F : Type*} [Field F] [NumberField F]

/-- **Identity theorem on `ℍ^F`, product form.** If `f` and `g` are holomorphic on `ℍ^F`,
`f * g = 0` pointwise and `f z₀ ≠ 0` for some `z₀`, then `g = 0`. -/
theorem IsHolomorphic.eq_zero_of_mul_eq_zero {f g : HilbertHalfSpace F → ℂ}
    (hf : IsHolomorphic f) (hg : IsHolomorphic g) (hfg : ∀ z, f z * g z = 0)
    {z₀ : HilbertHalfSpace F} (hz₀ : f z₀ ≠ 0) (z : HilbertHalfSpace F) : g z = 0 := by
  classical
  let lift : (InfinitePlace F → ℂ) → HilbertHalfSpace F :=
    fun x w ↦ UpperHalfPlane.ofComplex (x w)
  have hlift (y : HilbertHalfSpace F) : lift (fun w ↦ (y w : ℂ)) = y :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply (y w)
  let x₀ : InfinitePlace F → ℂ := fun w ↦ (z₀ w : ℂ)
  have hx₀ : x₀ ∈ halfSpaceSet F := fun w ↦ (z₀ w).im_pos
  have hopen : IsOpen {x ∈ halfSpaceSet F | f (lift x) ≠ 0} :=
    hf.continuousOn.isOpen_inter_preimage isOpen_halfSpaceSet isOpen_compl_singleton
  obtain ⟨V, hV, hVsub⟩ := isOpen_pi_iff'.mp hopen x₀ ⟨hx₀, by rwa [hlift z₀]⟩
  have hbox : ∀ x : InfinitePlace F → ℂ, (∀ w, 0 < (x w).im) → (∀ w, x w ∈ V w) →
      g (lift x) = 0 := fun x _ hxV ↦
    (mul_eq_zero.mp (hfg (lift x))).resolve_left (hVsub fun w _ ↦ hxV w).2
  have h := eq_zero_of_differentiableOn_halfSpace_of_box (G := fun x ↦ g (lift x)) hg
    (fun w ↦ (hV w).1) hx₀ (fun w ↦ (hV w).2) hbox (fun w ↦ (z w : ℂ)) fun w ↦ (z w).im_pos
  simpa [hlift z] using h

end Lib.HilbertGalois
