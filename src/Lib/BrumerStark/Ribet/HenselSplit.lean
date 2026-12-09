module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Instances.Matrix
import Lib.BrumerStark.Ribet.DeterminantBound
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.Henselian
import TauCeti.RepresentationTheory.Continuous.RibetLattice

/-!
# Hensel Diagonalization of Complex Conjugation and Odd-Characteristic Ribet Lattices

Specializes Tau Ceti's Hensel `2 × 2` matrix diagonalization
(`TauCeti.exists_conj_eq_diagonal_of_henselian_fin_two`) and Ribet lattice theorem
(`TauCeti.exists_stable_lattice_nonsplit_reduction`) to Dasgupta–Kakde (2023), §9.1–§9.2 (odd
residue characteristic, so `1 ≠ -1` in the residue field):

* Residual distinctness `1 ≠ -1` when `IsUnit (2 : A)`;
* Hensel diagonalization of `ρ(c)` with residual eigenvalues `1, -1`
  (`exists_conj_eq_diagonal_of_odd_conj`);
* Exact diagonalization `diag(1, -1)` when `ρ(c)^2 = 1`
  (`exists_conj_eq_diagonal_one_neg_one_of_sq_eq_one`);
* General DK §9.1 diagonalization of `ρ(τ)` with residual eigenvalues `1` and `u ≠ 1`
  (`exists_conj_eq_diagonal_of_char_ne_one`);
* Integral diagonal entries and off-diagonal product bounds in the Hensel basis
  (`exists_conj_diag_and_integral_entries`);
* Odd-conjugation wrapper for Ribet's stable nonsplit lattice
  (`exists_ribet_lattice_of_odd_conj`).
-/

@[expose] public section

noncomputable section

open Matrix Polynomial IsLocalRing

namespace Lib.BrumerStark.Ribet

section HenselDiagonalization

variable {A K : Type*} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)]
  [Field K] [Algebra A K] [FaithfulSMul A K]

/-- In a local ring where `2` is a unit (odd residue characteristic), `1 ≠ -1` in the residue
field. -/
theorem one_ne_neg_one_residueField (h2 : IsUnit (2 : A)) :
    (1 : ResidueField A) ≠ -1 := by
  let _ := ‹HenselianRing A (maximalIdeal A)›
  intro h
  have h0 : residue A (2 : A) = 0 := by
    rw [show (2 : A) = 1 + 1 by norm_num, map_add, map_one]
    linear_combination h
  exact (residue_ne_zero_iff_isUnit (2 : A)).mpr h2 h0

/-- Hensel diagonalization of a `2 × 2` matrix `M` (such as `ρ(c)` for complex conjugation `c`)
whose characteristic polynomial is integral over `A` and reduces to `(X - 1)(X + 1)` when `2 ∈ Aˣ`. -/
theorem exists_conj_eq_diagonal_of_odd_conj (h2 : IsUnit (2 : A))
    {M : Matrix (Fin 2) (Fin 2) K} {P : A[X]}
    (hP : P.map (algebraMap A K) = M.charpoly)
    (hPr : P.map (residue A) = (X - C (1 : ResidueField A)) * (X - C (-1 : ResidueField A))) :
    ∃ (Q : (Matrix (Fin 2) (Fin 2) K)ˣ) (α β : A),
      ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * M * Q =
        diagonal ![algebraMap A K α, algebraMap A K β] ∧
      residue A α = 1 ∧ residue A β = -1 :=
  TauCeti.exists_conj_eq_diagonal_of_henselian_fin_two (one_ne_neg_one_residueField h2) hP hPr

/-- When `M² = 1` (e.g. `ρ(c)` for an involution `c² = 1`) and `2 ∈ Aˣ`, the Hensel lifts `α, β`
are literally `1` and `-1`, so `M` is conjugate in `GL₂(K)` to `diag(1, -1)`. -/
theorem exists_conj_eq_diagonal_one_neg_one_of_sq_eq_one (h2 : IsUnit (2 : A))
    {M : Matrix (Fin 2) (Fin 2) K} {P : A[X]}
    (hsq : M * M = 1)
    (hP : P.map (algebraMap A K) = M.charpoly)
    (hPr : P.map (residue A) = (X - C (1 : ResidueField A)) * (X - C (-1 : ResidueField A))) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) K)ˣ,
      ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * M * Q =
        diagonal ![(1 : K), (-1 : K)] := by
  obtain ⟨Q, α, β, hQ, hα, hβ⟩ := exists_conj_eq_diagonal_of_odd_conj h2 hP hPr
  have hinj := FaithfulSMul.algebraMap_injective A K
  have hdiag_sq : diagonal ![algebraMap A K α, algebraMap A K β] *
      diagonal ![algebraMap A K α, algebraMap A K β] = 1 := by
    rw [← hQ]
    calc ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * M * Q *
          (((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * M * Q)
        = (Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) * M *
            ((Q : Matrix (Fin 2) (Fin 2) K) * (Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)) * M * Q := by
          simp only [Matrix.mul_assoc]
      _ = (Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) * (M * M) * Q := by
          simp [Matrix.mul_assoc]
      _ = 1 := by simp [hsq]
  have h1ne := one_ne_neg_one_residueField h2
  have hα_sq : algebraMap A K α * algebraMap A K α = 1 := by
    simpa using congrFun (congrFun hdiag_sq 0) 0
  have hβ_sq : algebraMap A K β * algebraMap A K β = 1 := by
    simpa using congrFun (congrFun hdiag_sq 1) 1
  have hα1 : algebraMap A K α = 1 := by
    rcases mul_self_eq_one_iff.mp hα_sq with h | h
    · exact h
    · exfalso
      have hα_neg : α = -1 := hinj (by simpa using h)
      rw [hα_neg, map_neg, map_one] at hα
      exact h1ne hα.symm
  have hβ1 : algebraMap A K β = -1 := by
    rcases mul_self_eq_one_iff.mp hβ_sq with h | h
    · exfalso
      have hβ_pos : β = 1 := hinj (by simpa using h)
      rw [hβ_pos, map_one] at hβ
      exact h1ne hβ
    · exact h
  refine ⟨Q, ?_⟩
  simpa [hα1, hβ1] using hQ

/-- General DK §9.1 Hensel diagonalization for `ρ(τ)` with residual characteristic polynomial
`(X - 1)(X - u)` (`u ≠ 1`). -/
theorem exists_conj_eq_diagonal_of_char_ne_one
    {M : Matrix (Fin 2) (Fin 2) K} {P : A[X]} {u : ResidueField A} (hu : u ≠ 1)
    (hP : P.map (algebraMap A K) = M.charpoly)
    (hPr : P.map (residue A) = (X - C (1 : ResidueField A)) * (X - C u)) :
    ∃ (Q : (Matrix (Fin 2) (Fin 2) K)ˣ) (α β : A),
      ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * M * Q =
        diagonal ![algebraMap A K α, algebraMap A K β] ∧
      residue A α = 1 ∧ residue A β = u :=
  TauCeti.exists_conj_eq_diagonal_of_henselian_fin_two hu.symm hP hPr

/-- In the Hensel eigenbasis of `ρ(g₀)` (where `χ(g₀) ≠ ψ(g₀)`), every conjugate `N(g) = Q⁻¹ ρ(g) Q`
has integral diagonal entries reducing to `χ(g)` and `ψ(g)`, and every off-diagonal product
`N(g)_{0,1} * N(h)_{1,0}` is integral with residue `0`. -/
theorem exists_conj_diag_and_integral_entries {G : Type*} [Group G]
    (ρ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ)
    (χ ψ : G →* (ResidueField A)ˣ) {g₀ : G} (hg₀ : (χ g₀ : ResidueField A) ≠ ψ g₀)
    (hchar : ∀ g : G, ∃ P : A[X],
      P.map (algebraMap A K) = (ρ g : Matrix (Fin 2) (Fin 2) K).charpoly ∧
      P.map (residue A) = (X - C (χ g : ResidueField A)) * (X - C (ψ g : ResidueField A))) :
    ∃ (Q : (Matrix (Fin 2) (Fin 2) K)ˣ) (a d : G → A),
      (∀ g : G,
        let N : Matrix (Fin 2) (Fin 2) K :=
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
            (ρ g : Matrix (Fin 2) (Fin 2) K) * Q
        algebraMap A K (a g) = N 0 0 ∧ algebraMap A K (d g) = N 1 1 ∧
        residue A (a g) = χ g ∧ residue A (d g) = ψ g) ∧
      (∀ g h : G,
        let Ng : Matrix (Fin 2) (Fin 2) K :=
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
            (ρ g : Matrix (Fin 2) (Fin 2) K) * Q
        let Nh : Matrix (Fin 2) (Fin 2) K :=
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
            (ρ h : Matrix (Fin 2) (Fin 2) K) * Q
        ∃ z : A, algebraMap A K z = Ng 0 1 * Nh 1 0 ∧ residue A z = 0) := by
  choose P hP hPr using hchar
  obtain ⟨Q, α, β, hQ, hα, hβ⟩ :=
    TauCeti.exists_conj_eq_diagonal_of_henselian_fin_two hg₀ (hP g₀) (hPr g₀)
  let N : G →* (Matrix (Fin 2) (Fin 2) K)ˣ := (MulAut.conj Q⁻¹).toMonoidHom.comp ρ
  have hN (g : G) : (N g : Matrix (Fin 2) (Fin 2) K) =
      ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) *
        (ρ g : Matrix (Fin 2) (Fin 2) K) * Q := by
    simp [N]
  have htr : ∀ g : G, ∃ t : A, algebraMap A K t = (N g : Matrix (Fin 2) (Fin 2) K).trace ∧
      residue A t = χ g + ψ g := by
    intro g
    rw [hN, trace_mul_cycle, Units.mul_inv, Matrix.one_mul]
    exact TauCeti.exists_algebraMap_eq_trace_fin_two (hP g) (hPr g)
  choose t ht htr_res using htr
  obtain ⟨w, hw⟩ : IsUnit (α - β) :=
    (residue_ne_zero_iff_isUnit _).mp (by rwa [map_sub, hα, hβ, sub_ne_zero])
  have hwK : algebraMap A K (w⁻¹ : Aˣ) * (algebraMap A K α - algebraMap A K β) = 1 := by
    rw [← map_sub, ← hw, ← map_mul, Units.inv_mul, map_one]
  have hwk : residue A (w⁻¹ : Aˣ) * ((χ g₀ : ResidueField A) - ψ g₀) = 1 := by
    rw [← hα, ← hβ, ← map_sub, ← hw, ← map_mul, Units.inv_mul, map_one]
  let a : G → A := fun g => (w⁻¹ : Aˣ) * (t (g₀ * g) - β * t g)
  let d : G → A := fun g => t g - a g
  have hdiag (g : G) : algebraMap A K (a g) = (N g : Matrix (Fin 2) (Fin 2) K) 0 0 ∧
      algebraMap A K (d g) = (N g : Matrix (Fin 2) (Fin 2) K) 1 1 ∧
      residue A (a g) = χ g ∧ residue A (d g) = ψ g := by
    have hmul := (mul_diag_entries_eq_trace_sub N (hN g₀ ▸ hQ) g).1
    have haK : algebraMap A K (a g) = (N g : Matrix (Fin 2) (Fin 2) K) 0 0 := by
      have h0 : (algebraMap A K α - algebraMap A K β) * (N g : Matrix (Fin 2) (Fin 2) K) 0 0 =
          algebraMap A K (t (g₀ * g) - β * t g) := by
        simpa [ht, map_sub, map_mul] using hmul
      calc algebraMap A K (a g)
          = algebraMap A K (w⁻¹ : Aˣ) * algebraMap A K (t (g₀ * g) - β * t g) := by
            simp [a, map_mul]
        _ = algebraMap A K (w⁻¹ : Aˣ) *
              ((algebraMap A K α - algebraMap A K β) * (N g : Matrix (Fin 2) (Fin 2) K) 0 0) := by
            rw [h0]
        _ = (algebraMap A K (w⁻¹ : Aˣ) * (algebraMap A K α - algebraMap A K β)) *
              (N g : Matrix (Fin 2) (Fin 2) K) 0 0 := by ring
        _ = (N g : Matrix (Fin 2) (Fin 2) K) 0 0 := by rw [hwK, one_mul]
    have har : residue A (a g) = χ g := by
      have hs' := htr_res (g₀ * g)
      have ht' := htr_res g
      simp only [map_mul, Units.val_mul] at hs'
      simp only [a, map_mul, map_sub, hβ]
      linear_combination residue A (w⁻¹ : Aˣ) * hs' -
        residue A (w⁻¹ : Aˣ) * (ψ g₀ : ResidueField A) * ht' + (χ g : ResidueField A) * hwk
    refine ⟨haK, ?_, har, ?_⟩
    · have htrN := trace_fin_two (N g : Matrix (Fin 2) (Fin 2) K)
      dsimp only [d]
      rw [map_sub, haK, ht, htrN]
      ring
    · dsimp only [d]
      rw [map_sub, har, htr_res]
      ring
  refine ⟨Q, a, d, fun g => by simpa only [← hN] using hdiag g, fun g h => ?_⟩
  refine ⟨a (g * h) - a g * a h, ?_, ?_⟩
  · simp only [← hN]
    rw [offDiag_zero_one_mul_one_zero N g h, ← (hdiag (g * h)).1, ← (hdiag g).1, ← (hdiag h).1,
      ← map_mul, ← map_sub]
  · rw [map_sub, (hdiag (g * h)).2.2.1, RingHom.map_mul, (hdiag g).2.2.1, (hdiag h).2.2.1,
      map_mul, Units.val_mul, sub_self]

end HenselDiagonalization

section RibetLatticeWrapper

variable {A K G : Type*} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)]
  [NormedField K] [Algebra A K] [FaithfulSMul A K]
  [Group G] [TopologicalSpace G] [CompactSpace G]

/-- Odd-conjugation specialization of `TauCeti.exists_stable_lattice_nonsplit_reduction`: when
`2 ∈ Aˣ` and an element `c ∈ G` satisfies `χ c = 1` and `ψ c = -1`, any continuous irreducible
`ρ : G →* GL₂(K)` with integral characteristic polynomials reducing to `(X - χ g)(X - ψ g)`
admits a stable lattice with upper-triangular nonsplit reduction. -/
theorem exists_ribet_lattice_of_odd_conj
    (h2 : IsUnit (2 : A))
    (hA : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : A, algebraMap A K a = x)
    (ρ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ)
    (hρ : Continuous fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) K))
    (hirr : ∀ W : Submodule K (Fin 2 → K),
      (∀ g, ∀ x ∈ W, (ρ g : Matrix (Fin 2) (Fin 2) K) *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤)
    (χ ψ : G →* (ResidueField A)ˣ) {c : G} (hχc : χ c = 1) (hψc : ψ c = -1)
    (hchar : ∀ g, ∃ P : A[X],
      P.map (algebraMap A K) = (ρ g : Matrix (Fin 2) (Fin 2) K).charpoly ∧
      P.map (residue A) = (X - C (χ g : ResidueField A)) * (X - C (ψ g : ResidueField A))) :
    ∃ (L : Submodule A (Fin 2 → K)) (b : Module.Basis (Fin 2) A L)
      (ρA : G →* (Matrix (Fin 2) (Fin 2) A)ˣ),
      Submodule.span K (L : Set (Fin 2 → K)) = ⊤ ∧
      (∀ g i, (ρ g : Matrix (Fin 2) (Fin 2) K) *ᵥ (b i : Fin 2 → K) =
        ∑ j, (ρA g : Matrix (Fin 2) (Fin 2) A) j i • (b j : Fin 2 → K)) ∧
      (∀ g, residue A ((ρA g : Matrix (Fin 2) (Fin 2) A) 0 0) = χ g ∧
        residue A ((ρA g : Matrix (Fin 2) (Fin 2) A) 1 1) = ψ g ∧
        residue A ((ρA g : Matrix (Fin 2) (Fin 2) A) 1 0) = 0) ∧
      ¬ ∃ v : ResidueField A, ∀ g,
        residue A ((ρA g : Matrix (Fin 2) (Fin 2) A) 0 1) =
          ((ψ g : ResidueField A) - (χ g : ResidueField A)) * v := by
  have hdistinct : χ ≠ ψ := fun h =>
    one_ne_neg_one_residueField h2 (by
      have := congrArg (fun f : G →* (ResidueField A)ˣ => (f c : ResidueField A)) h
      simpa [hχc, hψc] using this)
  exact TauCeti.exists_stable_lattice_nonsplit_reduction hA ρ hρ hirr χ ψ hdistinct hchar

end RibetLatticeWrapper

end Lib.BrumerStark.Ribet
