module

public import Lib.HilbertGalois.Carayol.CarayolQuatShortVector
public import Lib.HilbertGalois.Carayol.CarayolQuatTraceDual
import Lib.Speed

/-!
# The duals of moved quaternion lattices have a uniform first minimum

For `h` of reduced norm `1`, the Euclidean adjoint of left multiplication by `h` in weighted
coordinates is `S ∘ (star h •) ∘ S`, because left multiplication preserves the signed forms. So the
dual of `h • coords(L)` is `S (h • coords(L♯))`, and `exists_quatMoved_firstMin` applied to `L♯`
gives a uniform lower bound for its nonzero vectors.

* `inner_quatRealAct`: the adjoint identity.
* `exists_quatMoved_dual_firstMin`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms LinearMap.BilinForm
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatDualBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma inner_self_quatRealSign (D : QuatAlg F) (u : quatRealSpace F) :
    inner ℝ u (quatRealSign D u) = ∑ τ : InfinitePlace F, quatRealForm D τ u := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [quatRealForm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quatRealSign, RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_quatRealAct_sign {D : QuatAlg F}
    {h : ∀ τ : InfinitePlace F, D.atInfPlace τ} (hh : h ∈ quatRealNormOne D)
    (u v : quatRealSpace F) :
    inner ℝ (quatRealAct D h u) (quatRealSign D (quatRealAct D h v)) =
      inner ℝ u (quatRealSign D v) := by
  have hdiag (w : quatRealSpace F) :
      inner ℝ (quatRealAct D h w) (quatRealSign D (quatRealAct D h w)) =
        inner ℝ w (quatRealSign D w) := by
    rw [inner_self_quatRealSign, inner_self_quatRealSign]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [quatRealForm_act, hh τ, one_mul]
  have hpol (a b : quatRealSpace F) :
      inner ℝ (a + b) (quatRealSign D (a + b)) =
        inner ℝ a (quatRealSign D a) + inner ℝ b (quatRealSign D b) +
          2 * inner ℝ a (quatRealSign D b) := by
    rw [quatRealSign_add, inner_add_left, inner_add_right, inner_add_right]
    have hcomm : inner ℝ b (quatRealSign D a) = inner ℝ a (quatRealSign D b) := by
      rw [← inner_quatRealSign, real_inner_comm]
    linarith
  have h1 := hdiag (u + v)
  rw [quatRealAct_add] at h1
  have h2 := hpol (quatRealAct D h u) (quatRealAct D h v)
  have h3 := hpol u v
  have hu := hdiag u
  have hv := hdiag v
  linarith

/-- **Adjoint identity.** For `h` of reduced norm `1` at every real place, the adjoint of `h •` is
`S ∘ (star h •) ∘ S`. -/
theorem inner_quatRealAct {D : QuatAlg F} {h : ∀ τ : InfinitePlace F, D.atInfPlace τ}
    (hh : h ∈ quatRealNormOne D) (y z : quatRealSpace F) :
    inner ℝ (quatRealAct D h y) z =
      inner ℝ y (quatRealSign D (quatRealAct D (star h) (quatRealSign D z))) := by
  have hmul : quatRealAct D h (quatRealAct D (star h) (quatRealSign D z)) = quatRealSign D z := by
    rw [← quatRealAct_mul, (mul_star_of_mem_quatRealNormOne hh).1, quatRealAct_one]
  calc
    inner ℝ (quatRealAct D h y) z
        = inner ℝ (quatRealAct D h y) (quatRealSign D (quatRealSign D z)) := by
          rw [quatRealSign_involutive D z]
    _ = inner ℝ (quatRealAct D h y)
          (quatRealSign D (quatRealAct D h (quatRealAct D (star h) (quatRealSign D z)))) := by
          rw [hmul]
    _ = inner ℝ y (quatRealSign D (quatRealAct D (star h) (quatRealSign D z))) :=
          inner_quatRealAct_sign hh y (quatRealAct D (star h) (quatRealSign D z))

/-- The dual of a moved lattice is the sign twist of the moved trace-dual lattice. -/
theorem quatRealSign_mem_moved_of_mem_dual {D : QuatAlg F} {L L' : AddSubgroup D.Carrier}
    (hL' : ∀ z ∈ dualSubmodule (innerₗ (quatRealSpace F)) (quatRealLattice D L),
      quatRealSign D z ∈ quatRealLattice D L')
    {h : ∀ τ : InfinitePlace F, D.atInfPlace τ} (hh : h ∈ quatRealNormOne D)
    {z : quatRealSpace F} (hz : z ∈ dualSubmodule (innerₗ (quatRealSpace F)) (quatMovedLattice D h L)) :
    quatRealSign D z ∈ quatMovedLattice D h L' := by
  let w := quatRealAct D (star h) (quatRealSign D z)
  have hw_dual : quatRealSign D w ∈ dualSubmodule (innerₗ (quatRealSpace F)) (quatRealLattice D L) := by
    rw [mem_dualSubmodule]
    intro y hy
    rcases (mem_quatRealLattice_iff D L y).mp hy with ⟨x, hx, rfl⟩
    have hmem : quatRealAct D h (quatRealCoords D x) ∈ quatMovedLattice D h L :=
      (mem_quatMovedLattice_iff D h L _).mpr ⟨x, hx, rfl⟩
    have hzd := (mem_dualSubmodule (innerₗ (quatRealSpace F))).mp hz _ hmem
    simp only [innerₗ_apply_apply] at hzd ⊢
    rw [real_inner_comm, ← inner_quatRealAct hh (quatRealCoords D x) z, real_inner_comm]
    exact hzd
  have hw_lat : w ∈ quatRealLattice D L' := by
    have hmem := hL' (quatRealSign D w) hw_dual
    rwa [quatRealSign_involutive D w] at hmem
  rcases (mem_quatRealLattice_iff D L' w).mp hw_lat with ⟨x', hx', hx'w⟩
  refine (mem_quatMovedLattice_iff D h L' (quatRealSign D z)).mpr ⟨x', hx', ?_⟩
  rw [hx'w]
  dsimp [w]
  rw [← quatRealAct_mul, (mul_star_of_mem_quatRealNormOne hh).1, quatRealAct_one]

/-- **Uniform dual first minimum.** Some `ρ > 0` bounds from below the length of every nonzero
vector in the Euclidean dual of every moved lattice `h • coords(L)`, `h` of reduced norm `1`. -/
theorem exists_quatMoved_dual_firstMin {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ h ∈ quatRealNormOne D,
      ∀ z ∈ dualSubmodule (innerₗ (quatRealSpace F)) (quatMovedLattice D h L), z ≠ 0 → ρ ≤ ‖z‖ := by
  obtain ⟨L', hL'_lat, hL'⟩ := exists_quatTraceDual hL
  obtain ⟨ρ, hρ, hmin⟩ := exists_quatMoved_firstMin hF hindef hL'_lat
  refine ⟨ρ, hρ, fun h hh z hz hz0 ↦ ?_⟩
  have hSz_mem := quatRealSign_mem_moved_of_mem_dual hL' hh hz
  have hSz_ne : quatRealSign D z ≠ 0 := by
    intro h0
    have hnorm : ‖z‖ = 0 := by rw [← norm_quatRealSign D z, h0, norm_zero]
    exact hz0 (norm_eq_zero.mp hnorm)
  rw [← norm_quatRealSign D z]
  exact hmin h hh (quatRealSign D z) hSz_mem hSz_ne

end QuatDualBound

end Lib.HilbertGalois.Carayol
