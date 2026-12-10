module

public import Lib.HilbertGalois.Carayol.CarayolQuatShortVector
import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.HilbertGalois.Carayol.CarayolQuatDualBound
import Lib.PadicComparison.Descent.TestCategory

/-!
# Short independent vectors in moved quaternion lattices

Weak transference (`New.weak_transference_covering_radius`) and the uniform dual first minimum
give a uniform covering radius for `h • coords(L)`. Short vectors then span
(`New.span_norm_le_eq_top_of_covering`), so every moved lattice contains `dim ℝ^{4g}` linearly
independent vectors of length at most `R`, with `R` independent of `h`.

* `exists_quatMoved_covering`: uniform covering radius.
* `exists_quatMoved_short_independent`: independent short vectors `h • coords (x i)`, `x i ∈ L`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms LinearMap.BilinForm
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatCovering

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Uniform covering radius** of the moved lattices. -/
theorem exists_quatMoved_covering {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ r : ℝ, 0 < r ∧ ∀ h ∈ quatRealNormOne D, ∀ u : quatRealSpace F,
      ∃ y ∈ quatMovedLattice D h L, ‖u - y‖ ≤ r := by
  obtain ⟨ρ, hρ, h_dual⟩ := exists_quatMoved_dual_firstMin hF hindef hL
  have hm : 0 < Module.finrank ℝ (quatRealSpace F) := Module.finrank_pos
  refine ⟨(Module.finrank ℝ (quatRealSpace F) : ℝ) ^ 2 / ρ, by positivity, fun h hh u ↦ ?_⟩
  exact New.weak_transference_covering_radius (quatMovedLattice D h L) hρ (h_dual h hh) u

/-- **Short independent vectors.** Some `R` such that every moved lattice `h • coords(L)` contains
`finrank ℝ ℝ^{4g}` linearly independent vectors `h • coords (x i)`, `x i ∈ L`, of length `≤ R`. -/
theorem exists_quatMoved_short_independent {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ R : ℝ, 0 < R ∧ ∀ h ∈ quatRealNormOne D,
      ∃ x : Fin (Module.finrank ℝ (quatRealSpace F)) → D.Carrier,
        (∀ i, x i ∈ L) ∧
        LinearIndependent ℝ (fun i ↦ quatRealAct D h (quatRealCoords D (x i))) ∧
        ∀ i, ‖quatRealAct D h (quatRealCoords D (x i))‖ ≤ R := by
  obtain ⟨r, hr, h_cover⟩ := exists_quatMoved_covering hF hindef hL
  refine ⟨3 * r, by positivity, fun h hh ↦ ?_⟩
  let S : Set (quatRealSpace F) :=
    {y ∈ (quatMovedLattice D h L : Set (quatRealSpace F)) | ‖y‖ ≤ 3 * r}
  have h_span : Submodule.span ℝ S = ⊤ :=
    New.span_norm_le_eq_top_of_covering hr (h_cover h hh)
  obtain ⟨t, htS, h_span_t, h_li⟩ := exists_linearIndependent ℝ S
  have ht_span : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : t → quatRealSpace F)) := by
    rw [Subtype.range_coe, h_span_t, h_span]
  let b : Module.Basis t ℝ (quatRealSpace F) := Module.Basis.mk h_li ht_span
  let e : Fin (Module.finrank ℝ (quatRealSpace F)) ≃ t :=
    (b.indexEquiv (Module.finBasis ℝ (quatRealSpace F))).symm
  have hx : ∀ i : Fin (Module.finrank ℝ (quatRealSpace F)),
      ∃ x ∈ L, quatRealAct D h (quatRealCoords D x) = (e i : quatRealSpace F) := by
    intro i
    have hiS : (e i : quatRealSpace F) ∈ S := htS (e i).2
    exact (mem_quatMovedLattice_iff D h L _).1 hiS.1
  choose x hxL hx_eq using hx
  refine ⟨x, hxL, ?_, ?_⟩
  · have h_eq : (fun i ↦ quatRealAct D h (quatRealCoords D (x i))) = (fun i ↦ (e i : quatRealSpace F)) :=
      funext hx_eq
    rw [h_eq]
    exact h_li.comp e e.injective
  · intro i
    rw [hx_eq i]
    exact (htS (e i).2).2

end QuatCovering

end Lib.HilbertGalois.Carayol
