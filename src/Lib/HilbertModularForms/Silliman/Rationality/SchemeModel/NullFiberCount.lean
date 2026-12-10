module

public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.Henselian.Basic

/-!
# Countability of the Augmented Theta-Null Fibres (`SchemeModel.NullFiberCount`)

Roots-of-unity pigeonhole: if proportional theta-null vectors `(θ_s(τ)(0))_s` force the two points
of `ℍ^F` to lie in one `GL₂(F)`-orbit (hypothesis `horb`), then every fibre of the projective
augmented theta-null map `τ ↦ [rmAugNullForm j (τ)]_j` is countable.

* `countable_gl_orbit`: `{τ | ∃ γ : GL₂(F), γ • τ = τ₁}` is countable.
* `countable_augNull_fiber_of_orbit`: the fibre through `τ₀` is countable.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli TauCeti TauCeti.HilbertModular
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- `GL₂(F)` is countable for a number field `F`. -/
theorem countable_gl_two : Countable (GL (Fin 2) F) := by
  have : Countable F := Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  exact Function.Injective.countable (f := fun γ : GL (Fin 2) F ↦ (γ : Matrix (Fin 2) (Fin 2) F))
    Units.val_injective

/-- The set of points of `ℍ^F` mapped to `τ₁` by some element of `GL₂(F)` is countable. -/
theorem countable_gl_orbit (τ₁ : HilbertHalfSpace F) :
    {τ : HilbertHalfSpace F | ∃ γ : GL (Fin 2) F, γ • τ = τ₁}.Countable := by
  have := countable_gl_two (F := F)
  refine (Set.countable_range fun γ : GL (Fin 2) F ↦ γ⁻¹ • τ₁).mono ?_
  rintro τ ⟨γ, rfl⟩
  exact ⟨γ, inv_smul_smul γ τ⟩

/-- The set of `N`-th roots of a complex number is finite (`N ≠ 0`). -/
theorem finite_setOf_pow_eq {N : ℕ} (hN : N ≠ 0) (w : ℂ) : {z : ℂ | z ^ N = w}.Finite :=
  (Polynomial.nthRoots N w).toFinset.finite_toSet.subset fun z hz ↦ by
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hN)] using hz

/-- **Countable fibres from the orbit hypothesis.** If proportional theta-null vectors force the
points to be `GL₂(F)`-related, then the fibre through `τ₀` of the projective augmented theta-null
map is countable. -/
theorem countable_augNull_fiber_of_orbit (P : PolarizationData F) (cl : NarrowClassGroup F)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) [Fintype (RMLevelIndex (P.t cl) e (r * r * n))]
    (horb : ∀ τ₁ τ₂ : HilbertHalfSpace F,
      (∃ c : ℂ, c ≠ 0 ∧ ∀ s : RMLevelIndex (P.t cl) e (r * r * n),
        rmLevelThetaCoord (P.t cl) e n r τ₂ s 0 = c * rmLevelThetaCoord (P.t cl) e n r τ₁ s 0) →
      ∃ γ : GL (Fin 2) F, γ • τ₂ = τ₁)
    (τ₀ : HilbertHalfSpace F) :
    {τ : HilbertHalfSpace F | ∀ a b : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit,
      (rmAugNullForm P cl he hn hr a).1 τ * (rmAugNullForm P cl he hn hr b).1 τ₀ =
        (rmAugNullForm P cl he hn hr b).1 τ * (rmAugNullForm P cl he hn hr a).1 τ₀}.Countable := by
  set N : ℕ := 4 * 2 ^ Module.finrank ℚ F with hN
  have hN0 : N ≠ 0 := by positivity
  set θ : HilbertHalfSpace F → RMLevelIndex (P.t cl) e (r * r * n) → ℂ :=
    fun τ s ↦ rmLevelThetaCoord (P.t cl) e n r τ s 0 with hθ
  obtain ⟨s₀, hs₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t cl) he hn hr τ₀ hr1 0
  change θ τ₀ s₀ ≠ 0 at hs₀
  -- the normalised null vector and the finite set of its possible values on the fibre
  let f : HilbertHalfSpace F → RMLevelIndex (P.t cl) e (r * r * n) → ℂ :=
    fun τ s ↦ θ τ s / θ τ s₀
  let V : Set (RMLevelIndex (P.t cl) e (r * r * n) → ℂ) :=
    Set.pi Set.univ fun s ↦ {z : ℂ | z ^ N = (θ τ₀ s / θ τ₀ s₀) ^ N}
  have hV : V.Finite := Set.Finite.pi fun s ↦ finite_setOf_pow_eq hN0 _
  -- on the fibre, the `s₀`-coordinate does not vanish and `f τ ∈ V`
  have hkey (τ : HilbertHalfSpace F)
      (hτ : ∀ a b : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit,
        (rmAugNullForm P cl he hn hr a).1 τ * (rmAugNullForm P cl he hn hr b).1 τ₀ =
          (rmAugNullForm P cl he hn hr b).1 τ * (rmAugNullForm P cl he hn hr a).1 τ₀) :
      θ τ s₀ ≠ 0 ∧ f τ ∈ V := by
    have hrel (s : RMLevelIndex (P.t cl) e (r * r * n)) :
        θ τ s ^ N * θ τ₀ s₀ ^ N = θ τ s₀ ^ N * θ τ₀ s ^ N := hτ (Sum.inl s) (Sum.inl s₀)
    have hne : θ τ s₀ ≠ 0 := by
      intro h0
      obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t cl) he hn hr τ hr1 0
      have h := hrel s
      rw [h0, zero_pow hN0, zero_mul] at h
      exact hs (pow_eq_zero_iff hN0 |>.mp
        ((mul_eq_zero.mp h).resolve_right (pow_ne_zero N hs₀)))
    refine ⟨hne, fun s _ ↦ ?_⟩
    change (θ τ s / θ τ s₀) ^ N = (θ τ₀ s / θ τ₀ s₀) ^ N
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero N hne) (pow_ne_zero N hs₀)]
    exact (hrel s).trans (mul_comm _ _)
  -- the fibre is covered by finitely many countable pieces
  refine Set.Countable.mono (s₂ := ⋃ v ∈ V, {τ : HilbertHalfSpace F | θ τ s₀ ≠ 0 ∧ f τ = v})
    (fun τ hτ ↦ ?_) (hV.countable.biUnion fun v _ ↦ ?_)
  · obtain ⟨hne, hfV⟩ := hkey τ hτ
    exact Set.mem_biUnion hfV ⟨hne, rfl⟩
  · rcases Set.eq_empty_or_nonempty {τ : HilbertHalfSpace F | θ τ s₀ ≠ 0 ∧ f τ = v} with h | h
    · rw [h]; exact Set.countable_empty
    · obtain ⟨τ₁, hτ₁, hfτ₁⟩ := h
      refine (countable_gl_orbit τ₁).mono fun τ₂ ⟨hτ₂, hfτ₂⟩ ↦ ?_
      refine horb τ₁ τ₂ ⟨θ τ₂ s₀ / θ τ₁ s₀, div_ne_zero hτ₂ hτ₁, fun s ↦ ?_⟩
      have hs : θ τ₂ s / θ τ₂ s₀ = θ τ₁ s / θ τ₁ s₀ :=
        (congrFun hfτ₂ s).trans (congrFun hfτ₁ s).symm
      change θ τ₂ s = θ τ₂ s₀ / θ τ₁ s₀ * θ τ₁ s
      rw [div_eq_div_iff hτ₂ hτ₁] at hs
      field_simp
      linear_combination hs

end Lib.HilbertModularForms.Silliman.Rationality
