module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dirichlet Unit Theorem Constancy Lemma

Analytic constancy lemma used in `Irreducibility` (over totally real `F`) and `RibetWrench`
(over a quadratic extension `L / F`):
* `dirichlet_weighted_avg_const`: if `∏ σ : K →+* ℂ, (σ ε) ^ (m σ * N) = 1` for all units
  `ε : (𝓞 K)ˣ` (with `N > 0`), then `w ↦ (∑_{mk σ = w} m σ : ℝ) / w.mult` is constant on
  `InfinitePlace K`.
* `dirichlet_eq_at_realPlaces`: at any two real infinite places `w₁, w₂`, `m w₁.embedding = m w₂.embedding`.
* `dirichlet_const_of_isTotallyReal`: when `K` is totally real, `m` is constant on `K →+* ℂ`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.BrumerStark.Galois

/-- If a `ℤ`-weight function `m : (K →+* ℂ) → ℤ` satisfies `∏ σ, (σ ε) ^ (m σ * N) = 1` for every
unit `ε : (𝓞 K)ˣ` (with `0 < N`), then the average `(∑_{mk σ = w} m σ : ℝ) / w.mult` is constant
across all infinite places `w : InfinitePlace K`. -/
theorem dirichlet_weighted_avg_const {K : Type*} [Field K] [NumberField K]
    (m : (K →+* ℂ) → ℤ) {N : ℕ} (hN : 0 < N)
    (hprod : ∀ ε : (𝓞 K)ˣ, ∏ σ : K →+* ℂ, (σ ((ε : 𝓞 K) : K)) ^ (m σ * (N : ℤ)) = 1) :
    letI := Classical.decEq (InfinitePlace K)
    ∀ w₁ w₂ : InfinitePlace K,
      (∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w₁), (m σ : ℝ)) /
        (InfinitePlace.mult w₁ : ℝ) =
      (∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w₂), (m σ : ℝ)) /
        (InfinitePlace.mult w₂ : ℝ) := by
  classical
  let c : InfinitePlace K → ℝ := fun w ↦
    (∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w), (m σ : ℝ)) /
      (InfinitePlace.mult w : ℝ)
  have hmult_ne : ∀ w : InfinitePlace K, (InfinitePlace.mult w : ℝ) ≠ 0 := fun w ↦ by
    unfold InfinitePlace.mult; split_ifs <;> norm_num
  have hsum_zero : ∀ ε : (𝓞 K)ˣ,
      ∑ w : InfinitePlace K, c w * ((InfinitePlace.mult w : ℝ) * Real.log (w ((ε : 𝓞 K) : K))) = 0 := by
    intro ε
    have hnorm : ∏ σ : K →+* ℂ, ‖σ ((ε : 𝓞 K) : K)‖ ^ (m σ * (N : ℤ)) = 1 := by
      have h1 := congrArg norm (hprod ε)
      simpa only [norm_prod, norm_zpow, norm_one] using h1
    have hpos : ∀ σ : K →+* ℂ, 0 < ‖σ ((ε : 𝓞 K) : K)‖ := fun σ ↦ by
      rw [norm_pos_iff, map_ne_zero_iff σ σ.injective]
      exact (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero ε))
    have hlog0 : ∑ σ : K →+* ℂ, ((m σ : ℝ) * (N : ℝ)) * Real.log ‖σ ((ε : 𝓞 K) : K)‖ = 0 := by
      have h1 := congrArg Real.log hnorm
      rw [Real.log_one, Real.log_prod (fun σ _ ↦ (zpow_pos (hpos σ) _).ne')] at h1
      simpa only [Real.log_zpow, Int.cast_mul, Int.cast_natCast] using h1
    have hlog1 : ∑ σ : K →+* ℂ, (m σ : ℝ) * Real.log ((InfinitePlace.mk σ) ((ε : 𝓞 K) : K)) = 0 := by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hfac : (N : ℝ) * ∑ σ : K →+* ℂ, (m σ : ℝ) * Real.log ‖σ ((ε : 𝓞 K) : K)‖ = 0 := by
        rw [Finset.mul_sum]
        convert hlog0 using 2 with σ; ring
      exact (mul_eq_zero.mp hfac).resolve_left hN0
    have hfib : ∑ w : InfinitePlace K,
        (∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w), (m σ : ℝ)) *
          Real.log (w ((ε : 𝓞 K) : K)) = 0 := by
      rw [← hlog1, ← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (K →+* ℂ))) (t := (Finset.univ : Finset (InfinitePlace K)))
        (g := InfinitePlace.mk) (f := fun σ ↦ (m σ : ℝ) * Real.log ((InfinitePlace.mk σ) ((ε : 𝓞 K) : K)))
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [← hfib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [c]
    rw [← mul_assoc, div_mul_cancel₀ _ (hmult_ne w)]
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  let L : NumberField.Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ w : {w : InfinitePlace K // w ≠ w₀}, (c w.1 - c w₀) * v w
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hL_lat : ∀ x ∈ NumberField.Units.unitLattice K, L x = 0 := by
    intro x hx
    obtain ⟨ε, _, rfl⟩ := hx
    have hsplit := hsum_zero ε.toMul
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsplit
    have hsum_log : ∑ w : {w : InfinitePlace K // w ≠ w₀}, NumberField.Units.logEmbedding K ε w =
        -((InfinitePlace.mult w₀ : ℝ) * Real.log (w₀ ((ε.toMul : 𝓞 K) : K))) := by
      simpa [w₀, neg_mul] using NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component ε.toMul
    change ∑ w : {w : InfinitePlace K // w ≠ w₀}, (c w.1 - c w₀) *
      ((InfinitePlace.mult w.1 : ℝ) * Real.log (w.1 ((ε.toMul : 𝓞 K) : K))) = 0
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_eq : ∑ w : {w : InfinitePlace K // w ≠ w₀},
        (InfinitePlace.mult w.1 : ℝ) * Real.log (w.1 ((ε.toMul : 𝓞 K) : K)) =
        -((InfinitePlace.mult w₀ : ℝ) * Real.log (w₀ ((ε.toMul : 𝓞 K) : K))) := hsum_log
    rw [hsum_eq]; linear_combination hsplit
  have hL_zero : ∀ v : NumberField.Units.dirichletUnitTheorem.logSpace K, L v = 0 := fun v ↦ by
    have hv : v ∈ Submodule.span ℝ (NumberField.Units.unitLattice K : Set _) := by
      rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top K]; exact Submodule.mem_top
    exact Submodule.span_induction (fun x hx ↦ hL_lat x hx) (map_zero L)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hv
  have hcw : ∀ w : InfinitePlace K, c w = c w₀ := fun w ↦ by
    by_cases hw : w = w₀
    · exact hw ▸ rfl
    · let e : NumberField.Units.dirichletUnitTheorem.logSpace K :=
        Pi.single (M := fun _ ↦ ℝ) ⟨w, hw⟩ (1 : ℝ)
      have h1 := hL_zero e
      have h2 : L e = c w - c w₀ := by
        change ∑ u : {u : InfinitePlace K // u ≠ w₀}, (c u.1 - c w₀) * e u = _
        rw [Finset.sum_eq_single ⟨w, hw⟩]
        · simp [e]
        · intro u _ hu; simp [e, Pi.single_eq_of_ne hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
  exact fun w₁ w₂ ↦ (hcw w₁).trans (hcw w₂).symm

/-- At any real infinite place `w`, the only complex embedding inducing `w` is `w.embedding`. -/
lemma filter_infinitePlace_mk_eq_of_isReal {K : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)] {w : InfinitePlace K} (hw : w.IsReal) :
    Finset.univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = w) = {w.embedding} := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hσ
    rcases InfinitePlace.mk_eq_iff.mp (hσ.trans (InfinitePlace.mk_embedding w).symm) with h | h
    · exact h
    · have hconj : ComplexEmbedding.conjugate w.embedding = w.embedding :=
        ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
      ext x
      have hx := congrArg (fun f : K →+* ℂ ↦ star (f x)) h
      have hcx := congrArg (fun f : K →+* ℂ ↦ f x) hconj
      simpa [ComplexEmbedding.conjugate] using hx.trans hcx
  · intro hσ; rw [hσ, InfinitePlace.mk_embedding]

/-- Corollary of `dirichlet_weighted_avg_const`: at any two real infinite places `w₁, w₂` of `K`,
`m w₁.embedding = m w₂.embedding`. -/
theorem dirichlet_eq_at_realPlaces {K : Type*} [Field K] [NumberField K]
    (m : (K →+* ℂ) → ℤ) {N : ℕ} (hN : 0 < N)
    (hprod : ∀ ε : (𝓞 K)ˣ, ∏ σ : K →+* ℂ, (σ ((ε : 𝓞 K) : K)) ^ (m σ * (N : ℤ)) = 1)
    {w₁ w₂ : InfinitePlace K} (hw₁ : w₁.IsReal) (hw₂ : w₂.IsReal) :
    m w₁.embedding = m w₂.embedding := by
  classical
  have h := dirichlet_weighted_avg_const m hN hprod w₁ w₂
  rw [filter_infinitePlace_mk_eq_of_isReal hw₁, filter_infinitePlace_mk_eq_of_isReal hw₂,
    Finset.sum_singleton, Finset.sum_singleton, InfinitePlace.mult, InfinitePlace.mult] at h
  have h' : (m w₁.embedding : ℝ) = (m w₂.embedding : ℝ) := by simpa [hw₁, hw₂] using h
  exact Int.cast_injective h'

/-- Corollary of `dirichlet_eq_at_realPlaces`: on a totally real field `F`, `m` is constant. -/
theorem dirichlet_const_of_isTotallyReal {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (m : (F →+* ℂ) → ℤ) {N : ℕ} (hN : 0 < N)
    (hprod : ∀ ε : (𝓞 F)ˣ, ∏ σ : F →+* ℂ, (σ ((ε : 𝓞 F) : F)) ^ (m σ * (N : ℤ)) = 1)
    (σ₁ σ₂ : F →+* ℂ) : m σ₁ = m σ₂ := by
  have h1 : (InfinitePlace.mk σ₁).IsReal := NumberField.IsTotallyReal.isReal _
  have h2 : (InfinitePlace.mk σ₂).IsReal := NumberField.IsTotallyReal.isReal _
  have heq := dirichlet_eq_at_realPlaces m hN hprod h1 h2
  have he1 : (InfinitePlace.mk σ₁).embedding = σ₁ := by
    have hconj : ComplexEmbedding.conjugate σ₁ = σ₁ :=
      ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp h1)
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ₁)) with h | h
    · exact h
    · ext x
      have hx := congrArg (fun f : F →+* ℂ ↦ star (f x)) h
      have hcx := congrArg (fun f : F →+* ℂ ↦ f x) hconj
      simpa [ComplexEmbedding.conjugate] using hx.trans hcx
  have he2 : (InfinitePlace.mk σ₂).embedding = σ₂ := by
    have hconj : ComplexEmbedding.conjugate σ₂ = σ₂ :=
      ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp h2)
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ₂)) with h | h
    · exact h
    · ext x
      have hx := congrArg (fun f : F →+* ℂ ↦ star (f x)) h
      have hcx := congrArg (fun f : F →+* ℂ ↦ f x) hconj
      simpa [ComplexEmbedding.conjugate] using hx.trans hcx
  rwa [he1, he2] at heq

end Lib.BrumerStark.Galois
