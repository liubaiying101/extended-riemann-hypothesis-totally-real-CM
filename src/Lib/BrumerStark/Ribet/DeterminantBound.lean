module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet
import TauCeti.RingTheory.FittingIdeal.Length

/-!
# Determinant/Trace Identities and Matrix-Entry Valuation Bounds

Algebraic preliminaries for `2 × 2` representations over commutative rings, discrete valuation
rings, and local `ℤ_ℓ`-algebras `𝕋` used throughout Dasgupta–Kakde (2023), §9:

* `2 × 2` trace/determinant identities and off-diagonal product formulas (`offDiag_mul_eq_sub`,
  `diag_entries_of_diag_elem`);
* Reducibility-ideal congruences for diagonal and off-diagonal matrix entries
  (`diag_sub_mem_ideal_of_trace_congr`, `offDiag_mul_mem_ideal_of_trace_congr`);
* Discrete valuation bounds on `b(g) c(h)` in terms of trace congruences modulo `ϖ^m`
  (`le_addVal_offDiag_mul_of_trace_congr`);
* Fitting-ideal determinant/colength bridge and `2 × 2` Ribet-polynomial specialization linking
  Tau Ceti `Charpoly.Ribet` and `FittingIdeal.{Determinant,Matrix,Length}`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial IsDiscreteValuationRing Module Submodule

namespace Lib.BrumerStark.Ribet

section MatrixTwoByTwo

variable {R G : Type*} [CommRing R] [Group G]

/-- Off-diagonal product identity `(0, 1) * (1, 0)` for a `2 × 2` multiplicative representation:
`b(g) * c(h) = a(g * h) - a(g) * a(h)`. -/
theorem offDiag_zero_one_mul_one_zero (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (g h : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * (ρ h : Matrix (Fin 2) (Fin 2) R) 1 0 =
      (ρ (g * h) : Matrix (Fin 2) (Fin 2) R) 0 0 -
        (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 * (ρ h : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Symmetric off-diagonal product identity `(1, 0) * (0, 1)`:
`c(g) * b(h) = d(g * h) - d(g) * d(h)`. -/
theorem offDiag_one_zero_mul_zero_one (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (g h : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 1 0 * (ρ h : Matrix (Fin 2) (Fin 2) R) 0 1 =
      (ρ (g * h) : Matrix (Fin 2) (Fin 2) R) 1 1 -
        (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 * (ρ h : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Recovery of diagonal entries from traces when `ρ(g₀) = diag(α, β)` with `α - β` a unit:
`(α - β) * a(g) = tr(ρ(g₀ g)) - β * tr(ρ(g))` and
`(α - β) * d(g) = α * tr(ρ(g)) - tr(ρ(g₀ g))`. -/
theorem mul_diag_entries_eq_trace_sub (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ)
    {g₀ : G} {α β : R}
    (hg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) R) = diagonal ![α, β]) (g : G) :
    (α - β) * (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 =
        (ρ (g₀ * g) : Matrix (Fin 2) (Fin 2) R).trace -
          β * (ρ g : Matrix (Fin 2) (Fin 2) R).trace ∧
      (α - β) * (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 =
        α * (ρ g : Matrix (Fin 2) (Fin 2) R).trace -
          (ρ (g₀ * g) : Matrix (Fin 2) (Fin 2) R).trace := by
  have htr : (ρ g : Matrix (Fin 2) (Fin 2) R).trace =
      (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 + (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 :=
    trace_fin_two _
  have htrg₀ : (ρ (g₀ * g) : Matrix (Fin 2) (Fin 2) R).trace =
      α * (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 + β * (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 := by
    rw [map_mul, Units.val_mul, hg₀, trace_fin_two]
    simp only [diagonal_mul, cons_val_zero, cons_val_one]
  exact ⟨by linear_combination -htrg₀ + β * htr, by linear_combination htrg₀ - α * htr⟩

/-- If `ρ(g₀) = diag(α, β)` with `IsUnit (α - β)` and `tr(ρ(g)) ≡ χ(g) + ψ(g) (mod I)` with
`α ≡ χ(g₀)`, `β ≡ ψ(g₀) (mod I)`, then the diagonal entries satisfy
`a(g) ≡ χ(g)` and `d(g) ≡ ψ(g) (mod I)`. -/
theorem diag_sub_mem_ideal_of_trace_congr (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ)
    (I : Ideal R) (χ ψ : G →* Rˣ) {g₀ : G} {α β : R}
    (hg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) R) = diagonal ![α, β])
    (hunit : IsUnit (α - β))
    (hα : α - (χ g₀ : R) ∈ I) (hβ : β - (ψ g₀ : R) ∈ I)
    (htr : ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R).trace - ((χ g : R) + (ψ g : R)) ∈ I)
    (g : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 0 0 - (χ g : R) ∈ I ∧
      (ρ g : Matrix (Fin 2) (Fin 2) R) 1 1 - (ψ g : R) ∈ I := by
  let q := Ideal.Quotient.mk I
  have hqα : q α = q (χ g₀ : R) := Ideal.Quotient.eq.2 hα
  have hqβ : q β = q (ψ g₀ : R) := Ideal.Quotient.eq.2 hβ
  have hqtr (x : G) : q (ρ x : Matrix (Fin 2) (Fin 2) R).trace = q (χ x : R) + q (ψ x : R) := by
    simpa only [map_add] using Ideal.Quotient.eq.2 (htr x)
  have htr₀ : q (ρ (g₀ * g) : Matrix (Fin 2) (Fin 2) R).trace =
      q (χ g₀ : R) * q (χ g : R) + q (ψ g₀ : R) * q (ψ g : R) := by
    simpa [map_mul] using hqtr (g₀ * g)
  obtain ⟨h0, h1⟩ := mul_diag_entries_eq_trace_sub ρ hg₀ g
  have h0q : q (α - β) * q ((ρ g : Matrix (Fin 2) (Fin 2) R) 0 0) = q (α - β) * q (χ g : R) := by
    have h := congrArg q h0
    simp only [RingHom.map_sub, RingHom.map_mul] at h
    rw [htr₀, hqtr g, hqα, hqβ] at h
    rw [map_sub, hqα, hqβ]
    linear_combination h
  have h1q : q (α - β) * q ((ρ g : Matrix (Fin 2) (Fin 2) R) 1 1) = q (α - β) * q (ψ g : R) := by
    have h := congrArg q h1
    simp only [RingHom.map_sub, RingHom.map_mul] at h
    rw [htr₀, hqtr g, hqα, hqβ] at h
    rw [map_sub, hqα, hqβ]
    linear_combination h
  have hqu : IsUnit (q (α - β)) := hunit.map q
  exact ⟨Ideal.Quotient.eq.1 (hqu.mul_left_cancel h0q),
    Ideal.Quotient.eq.1 (hqu.mul_left_cancel h1q)⟩

/-- Under the same trace congruence modulo `I`, every off-diagonal product `b(g) * c(h)` lies in
the reducibility ideal `I`. -/
theorem offDiag_mul_mem_ideal_of_trace_congr (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ)
    (I : Ideal R) (χ ψ : G →* Rˣ) {g₀ : G} {α β : R}
    (hg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) R) = diagonal ![α, β])
    (hunit : IsUnit (α - β))
    (hα : α - (χ g₀ : R) ∈ I) (hβ : β - (ψ g₀ : R) ∈ I)
    (htr : ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R).trace - ((χ g : R) + (ψ g : R)) ∈ I)
    (g h : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) 0 1 * (ρ h : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ I := by
  have ha (x : G) :
      Ideal.Quotient.mk I ((ρ x : Matrix (Fin 2) (Fin 2) R) 0 0) =
        Ideal.Quotient.mk I (χ x : R) :=
    Ideal.Quotient.eq.2 (diag_sub_mem_ideal_of_trace_congr ρ I χ ψ hg₀ hunit hα hβ htr x).1
  rw [offDiag_zero_one_mul_one_zero, ← Ideal.Quotient.eq_zero_iff_mem,
    RingHom.map_sub, RingHom.map_mul, ha (g * h), ha g, ha h,
    map_mul, Units.val_mul, RingHom.map_mul, sub_self]

/-- Over an `A`-algebra `K` with `[FaithfulSMul A K]`, if `ρ(g₀) = diag(α, β)` with `α, β ∈ A` and
`IsUnit (α - β)` in `A`, and `tr(ρ(g)) ∈ A` for all `g`, then the diagonal entries of `ρ(g)` and
all products `b(g) c(h)` lie in the image of `A`. -/
theorem diag_and_offDiag_mul_mem_range_of_trace_mem {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (ρ : G →* (Matrix (Fin 2) (Fin 2) K)ˣ) {g₀ : G} {α β : A}
    (hg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) K) = diagonal ![algebraMap A K α, algebraMap A K β])
    (hunit : IsUnit (α - β))
    (htr : ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) K).trace ∈ (algebraMap A K).range) (g h : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) K) 0 0 ∈ (algebraMap A K).range ∧
      (ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 ∈ (algebraMap A K).range ∧
      (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 * (ρ h : Matrix (Fin 2) (Fin 2) K) 1 0 ∈
        (algebraMap A K).range := by
  have hdiag (x : G) :
      (ρ x : Matrix (Fin 2) (Fin 2) K) 0 0 ∈ (algebraMap A K).range ∧
        (ρ x : Matrix (Fin 2) (Fin 2) K) 1 1 ∈ (algebraMap A K).range := by
    obtain ⟨t, ht⟩ := htr x
    obtain ⟨s, hs⟩ := htr (g₀ * x)
    obtain ⟨u, hu⟩ := hunit
    have huK : algebraMap A K (↑u⁻¹ : A) * (algebraMap A K α - algebraMap A K β) = 1 := by
      rw [← map_sub, ← hu, ← map_mul, Units.inv_mul, map_one]
    obtain ⟨h0, h1⟩ := mul_diag_entries_eq_trace_sub ρ hg₀ x
    refine ⟨⟨↑u⁻¹ * (s - β * t), ?_⟩, ⟨↑u⁻¹ * (α * t - s), ?_⟩⟩
    · rw [map_mul, map_sub, map_mul, hs, ht]
      linear_combination -algebraMap A K ↑u⁻¹ * h0 + (ρ x : Matrix (Fin 2) (Fin 2) K) 0 0 * huK
    · rw [map_mul, map_sub, map_mul, hs, ht]
      linear_combination -algebraMap A K ↑u⁻¹ * h1 + (ρ x : Matrix (Fin 2) (Fin 2) K) 1 1 * huK
  refine ⟨(hdiag g).1, (hdiag g).2, ?_⟩
  rw [offDiag_zero_one_mul_one_zero]
  exact sub_mem (hdiag (g * h)).1 (mul_mem (hdiag g).1 (hdiag h).1)

end MatrixTwoByTwo

section DVRValuationBounds

variable {O G : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Group G]

/-- Discrete-valuation lower bound on off-diagonal matrix entries: if
`tr(ρ(g)) ≡ χ(g) + ψ(g) (mod ϖ^m)` with `ρ(g₀) = diag(α, β)`, `IsUnit (α - β)`, and
`α ≡ χ(g₀), β ≡ ψ(g₀) (mod ϖ^m)`, then `m ≤ v(b(g)) + v(c(h))` in `ℕ∞`. -/
theorem le_addVal_offDiag_mul_of_trace_congr {ϖ : O} (hϖ : Irreducible ϖ)
    (ρ : G →* (Matrix (Fin 2) (Fin 2) O)ˣ) (χ ψ : G →* Oˣ) {g₀ : G} {α β : O} {m : ℕ}
    (hg₀ : (ρ g₀ : Matrix (Fin 2) (Fin 2) O) = diagonal ![α, β])
    (hunit : IsUnit (α - β))
    (hα : ϖ ^ m ∣ α - (χ g₀ : O)) (hβ : ϖ ^ m ∣ β - (ψ g₀ : O))
    (htr : ∀ g : G, ϖ ^ m ∣ (ρ g : Matrix (Fin 2) (Fin 2) O).trace - ((χ g : O) + (ψ g : O)))
    (g h : G) :
    (m : ℕ∞) ≤
      addVal O ((ρ g : Matrix (Fin 2) (Fin 2) O) 0 1) +
        addVal O ((ρ h : Matrix (Fin 2) (Fin 2) O) 1 0) := by
  have hdvd : ϖ ^ m ∣
      (ρ g : Matrix (Fin 2) (Fin 2) O) 0 1 * (ρ h : Matrix (Fin 2) (Fin 2) O) 1 0 :=
    Ideal.mem_span_singleton.1 <|
      offDiag_mul_mem_ideal_of_trace_congr ρ (Ideal.span {ϖ ^ m}) χ ψ hg₀ hunit
        (Ideal.mem_span_singleton.2 hα) (Ideal.mem_span_singleton.2 hβ)
        (fun x ↦ Ideal.mem_span_singleton.2 (htr x)) g h
  rw [← addVal_le_iff_dvd, hϖ.addVal_pow, AddValuation.map_mul] at hdvd
  exact hdvd

end DVRValuationBounds

section FittingAndRibetGlue

variable {O R : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [Algebra O R]

/-- Fitting-ideal determinant / colength bridge (gluing `TauCeti.RingTheory.FittingIdeal.Length`
and `Determinant`): for an `O`-algebra map `π : R →ₐ[O] O` and an `R`-submodule `N ≤ (ι → R)`,
some `F ∈ Fitt_0^R((ι → R) ⧸ N)` satisfies `v(π F) = length_O((ι → O) ⧸ π(N))`. -/
theorem exists_mem_fittingIdeal_addVal_eq_length {ι : Type*} [Fintype ι]
    (π : R →ₐ[O] O) (N : Submodule R (ι → R)) :
    ∃ F ∈ TauCeti.fittingIdeal R ((ι → R) ⧸ N) 0,
      addVal O (π F) =
        Module.length O ((ι → O) ⧸ (N.restrictScalars O).map (π.toLinearMap.compLeft ι)) := by
  have : Nontrivial R := RingHom.domain_nontrivial π.toRingHom
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker N.mkQ_surjective, N.ker_mkQ, Nat.sub_zero,
    Module.finrank_fintype_fun_eq_card]
  exact Submodule.exists_mem_minorsIdeal_addVal_eq_length π N

/-- Adjoining an `O`-submodule `P` of colength at most `n` modulo `N` shifts the zeroth Fitting
ideal by at most `ϖ ^ n`. -/
theorem pow_mul_fittingIdeal_sup_le {ι : Type*} [Fintype ι] {ϖ : O} (hϖ : Irreducible ϖ)
    (N : Submodule R (ι → R)) (P : Submodule O (ι → R)) {n : ℕ}
    (hP : Module.length O (P.map (N.restrictScalars O).mkQ) ≤ n) {d : R}
    (hd : d ∈ TauCeti.fittingIdeal R ((ι → R) ⧸ (N ⊔ Submodule.span R (P : Set (ι → R)))) 0) :
    algebraMap O R (ϖ ^ n) * d ∈ TauCeti.fittingIdeal R ((ι → R) ⧸ N) 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (algebraMap O R (ϖ ^ n) * d) 0]
    exact zero_mem _
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker N.mkQ_surjective, N.ker_mkQ, Nat.sub_zero,
    Module.finrank_fintype_fun_eq_card]
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker
      (N ⊔ Submodule.span R (P : Set (ι → R))).mkQ_surjective,
    Submodule.ker_mkQ, Nat.sub_zero, Module.finrank_fintype_fun_eq_card] at hd
  exact Submodule.pow_mul_mem_minorsIdeal_of_length_map_mkQ_le hϖ hP hd

/-- `2 × 2` specialization of `AlgHom.exists_ribet_polynomial`: for `ρ : Λ →ₐ[R] Matrix (Fin 2) (Fin 2) L`,
having traces and determinants in the image of `R` on a spanning set suffices to produce the
Ribet polynomial `P ∈ R[X]` whose constant term is the block determinant of `B`. -/
theorem exists_ribet_polynomial_fin_two {L Λ N : Type*} [CommRing L] [Algebra R L] [Ring Λ]
    [Algebra R Λ] [Fintype N] [DecidableEq N]
    (ρ : Λ →ₐ[R] Matrix (Fin 2) (Fin 2) L)
    (hρ : Submodule.span R
        {w : Λ | (ρ w).trace ∈ (algebraMap R L).range ∧ (ρ w).det ∈ (algebraMap R L).range} = ⊤)
    (𝔞 : TwoSidedIdeal Λ) (h𝔞 : ∀ w, ρ w = 0 → w ∈ 𝔞) (y : N → Λ) (ρ₀ : Λ) (B : Matrix N N Λ)
    (hB : ∀ i, ∃ a ∈ 𝔞, ∃ z ∈ Submodule.span Λ (Set.range y), (B *ᵥ y) i = a + z * ρ₀) :
    ∃ P : R[X],
      algebraMap R L (P.eval 0) = (Matrix.comp N N (Fin 2) (Fin 2) L (B.map ρ)).det ∧
      (∀ z ∈ Submodule.span Λ (Set.range y), z * aeval ρ₀ P ∈ 𝔞) ∧
      (∀ ρ₁ : Λ, (ρ (ρ₁ * aeval ρ₀ P)).trace ∈ (algebraMap R L).range) ∧
      ∀ (ρ₁ : Λ) (δ : R), (∃ z ∈ Submodule.span Λ (Set.range y), ρ z = algebraMap R _ δ) →
        ∃ a ∈ 𝔞, algebraMap R L δ * (ρ (ρ₁ * aeval ρ₀ P)).trace = (ρ a).trace := by
  refine AlgHom.exists_ribet_polynomial ρ ?_ 𝔞 h𝔞 y ρ₀ B hB
  rw [eq_top_iff, ← hρ]
  refine Submodule.span_mono fun w ⟨htr, hdet⟩ k ↦ ?_
  rcases subsingleton_or_nontrivial L with hL | hL
  · exact ⟨0, Subsingleton.elim _ _⟩
  rw [Matrix.charpoly_fin_two]
  rcases k with _ | _ | _ | k
  · simpa [coeff_C] using hdet
  · simpa [coeff_C] using neg_mem htr
  · simp
  · simp [coeff_X_pow]

end FittingAndRibetGlue

end Lib.BrumerStark.Ribet
