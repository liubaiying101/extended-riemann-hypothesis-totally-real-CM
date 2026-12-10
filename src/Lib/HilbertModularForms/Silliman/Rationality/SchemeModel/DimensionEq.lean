module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.HolomorphicRank
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Exact Dimension of a Cone Noether Normalization (`SchemeModel.DimensionEq`)

Item (a) of the scheme-side inputs, in abstract form. Let `θ : ι → 𝒪(ℍ^F)` be a finite tuple of
holomorphic functions whose **projective point has countable fibres**
(`hfib : ∀ τ₀, {τ | [θ(τ)] = [θ(τ₀)]}.Countable`), and let `Λ` be a cone Noether normalization of
`θ` of dimension `d`, with `f_j = Λ_j · θ`:

1. `exists_monic_eval_ratio_eq_zero`: every ratio `θ_i / f₀` is a root of a monic polynomial over
   `ℂ[x_1, …, x_d]`, `x_k = f_k / f₀`, pointwise on `{f₀ ≠ 0}`.
2. `countable_ratio_fiber`: every fibre of `x = f / f₀ : {f₀ ≠ 0} → ℂ^d` is countable.
3. `card_infinitePlace_le_of_isNoetherNormalization`: `g = [F : ℚ] ≤ d` (a holomorphic map
   `ℍ^g → ℂ^d` with `d < g` has an uncountable fibre).
4. `exists_hasFDerivAt_equiv_of_isNoetherNormalization`: for `d = g` the Jacobian of `x` is
   invertible at some point of `{f₀ ≠ 0}`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

variable {ι : Type} [Fintype ι]

omit [NumberField.IsTotallyReal F] in
/-- **Integrality from a cone Noether normalization, pointwise:** each ratio `θ_i / f₀` is a root
of a monic polynomial with coefficients in `ℂ[x_1, …, x_d]`, `x_k = f_k / f₀`. -/
theorem exists_monic_eval_ratio_eq_zero (θ : ι → HolomorphicHalfSpaceRing F) {d : ℕ}
    {Λ : Fin (d + 1) → ι → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)))
    (hΛ0 : ∑ a, Λ 0 a • θ a ≠ 0) (i : ι) :
    ∃ Q : (MvPolynomial (Fin d) ℂ)[X], Q.Monic ∧
      ∀ τ : HilbertHalfSpace F, (∑ a, Λ 0 a • θ a).1 τ ≠ 0 →
        (Q.map (MvPolynomial.eval (fun k : Fin d ↦
          (∑ a, Λ k.succ a • θ a).1 τ / (∑ a, Λ 0 a • θ a).1 τ))).eval
          ((θ i).1 τ / (∑ a, Λ 0 a • θ a).1 τ) = 0 := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ _ L
  let f : Fin (d + 1) → HolomorphicHalfSpaceRing F := fun j ↦ ∑ a, Λ j a • θ a
  have hlin (j : Fin (d + 1)) : ∑ a, Λ j a • emb (θ a) = emb (f j) := by
    simp [f, map_sum, map_smul]
  have hf0 : emb (f 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hΛ0
  let v : ι → L := fun a ↦ (emb (f 0))⁻¹ * emb (θ a)
  have hcone : TauCeti.LiesOnCone ℂ (fun a ↦ emb (θ a)) v :=
    (TauCeti.liesOnCone_refl (k := ℂ) (fun a ↦ emb (θ a))).smul_right _
  let x' : Fin d → L := fun k ↦ emb (f k.succ) / emb (f 0)
  let φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] L := MvPolynomial.aeval x'
  have hsum (j : Fin (d + 1)) : ∑ a, Λ j a • v a = emb (f j) / emb (f 0) := by
    rw [← hlin j, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [v, Algebra.smul_def]
    ring
  have hS (j : Fin (d + 1)) : ∑ a, Λ j a • v a ∈ φ.range := by
    rw [hsum j]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [div_self hf0]; exact one_mem _
    · exact ⟨MvPolynomial.X k, by simp [φ, x']⟩
  obtain ⟨q, hq_monic, hq_eval⟩ :=
    (TauCeti.isNoetherNormalization_iff.mp hNN).2 L v hcone φ.range hS i
  obtain ⟨Q, hQ_map, -, hQ_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts q).mpr
      (Polynomial.map_surjective φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective q))
    hq_monic
  have hQ_eval : Q.eval₂ (φ : MvPolynomial (Fin d) ℂ →+* L) (v i) = 0 := by
    rw [← hq_eval, ← hQ_map, Polynomial.eval₂_map]
    rfl
  refine ⟨Q, hQ_monic, fun τ hτ ↦ ?_⟩
  have hvi : v i = algebraMap (HolomorphicHalfSpaceRing F) L (θ i) /
      algebraMap (HolomorphicHalfSpaceRing F) L (f 0 ^ 1) := by
    simp only [v, pow_one]
    rw [div_eq_inv_mul]; rfl
  have hφ : (φ : MvPolynomial (Fin d) ℂ →+* L) = MvPolynomial.eval₂Hom (algebraMap ℂ L)
      (fun k : Fin d ↦ algebraMap (HolomorphicHalfSpaceRing F) L (f k.succ) /
        algebraMap (HolomorphicHalfSpaceRing F) L (f 0)) := rfl
  rw [hφ, hvi] at hQ_eval
  have h := eval_algDep_at_halfSpace (f₀ := f 0) (num := θ i) hΛ0
    (f_basis := fun k : Fin d ↦ f k.succ) (r := 1) hQ_eval (τ := τ)
    (x := fun k ↦ (f k.succ).1 τ / (f 0).1 τ) hτ (fun k ↦ (div_mul_cancel₀ _ hτ).symm)
  rwa [pow_one] at h

/-- **Countable fibres of the Noether coordinates:** if the projective point `[θ(τ)]` has
countable fibres, then so does `x = f / f₀` on `{f₀ ≠ 0}`. -/
theorem countable_ratio_fiber (θ : ι → HolomorphicHalfSpaceRing F) {d : ℕ}
    {Λ : Fin (d + 1) → ι → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)))
    (hΛ0 : ∑ a, Λ 0 a • θ a ≠ 0)
    (hfib : ∀ τ₀ : HilbertHalfSpace F, {τ : HilbertHalfSpace F |
      ∀ a b, (θ a).1 τ * (θ b).1 τ₀ = (θ b).1 τ * (θ a).1 τ₀}.Countable)
    (c : Fin d → ℂ) :
    {z : Fin (Fintype.card (InfinitePlace F)) → ℂ | z ∈ halfSpaceFinSet F ∧
      (∑ a, Λ 0 a • θ a).1 (halfSpaceOfFin z) ≠ 0 ∧
      (fun k : Fin d ↦ (∑ a, Λ k.succ a • θ a).1 (halfSpaceOfFin z) /
        (∑ a, Λ 0 a • θ a).1 (halfSpaceOfFin z)) = c}.Countable := by
  choose Q hQ_monic hQ using fun i ↦ exists_monic_eval_ratio_eq_zero θ hNN hΛ0 i
  set f₀ : HolomorphicHalfSpaceRing F := ∑ a, Λ 0 a • θ a with hf₀
  let V : Set (ι → ℂ) := Set.pi Set.univ fun i ↦
    {y : ℂ | ((Q i).map (MvPolynomial.eval c)).IsRoot y}
  have hV : V.Finite := Set.Finite.pi fun i ↦
    Polynomial.finite_setOfPred_isRoot ((hQ_monic i).map _).ne_zero
  let Sv (v : ι → ℂ) : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
    {z | z ∈ halfSpaceFinSet F ∧ f₀.1 (halfSpaceOfFin z) ≠ 0 ∧
      ∀ i, (θ i).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z) = v i}
  have hSv (v : ι → ℂ) : (Sv v).Countable := by
    by_cases hne : (Sv v).Nonempty
    · obtain ⟨z₀, hz₀, hz₀0, hz₀v⟩ := hne
      refine ((hfib (halfSpaceOfFin z₀)).image finOfHalfSpace).mono ?_
      rintro z ⟨hz, hz0, hzv⟩
      refine ⟨halfSpaceOfFin z, fun a b ↦ ?_, finOfHalfSpace_halfSpaceOfFin hz⟩
      have e1 (a : ι) : (θ a).1 (halfSpaceOfFin z) = v a * f₀.1 (halfSpaceOfFin z) :=
        (div_eq_iff hz0).mp (hzv a)
      have e2 (a : ι) : (θ a).1 (halfSpaceOfFin z₀) = v a * f₀.1 (halfSpaceOfFin z₀) :=
        (div_eq_iff hz₀0).mp (hz₀v a)
      rw [e1 a, e1 b, e2 a, e2 b]; ring
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.countable_empty
  refine (hV.countable.biUnion fun v _ ↦ hSv v).mono ?_
  rintro z ⟨hz, hz0, hzc⟩
  refine Set.mem_biUnion (x := fun i ↦ (θ i).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
    (fun i _ ↦ ?_) ⟨hz, hz0, fun _ ↦ rfl⟩
  have h := hQ i (halfSpaceOfFin z) hz0
  rw [hzc] at h
  exact h

/-- The Noether coordinates `x = f / f₀` are holomorphic on the open set `{f₀ ≠ 0}`. -/
theorem isOpen_and_differentiableOn_ratio (f₀ : HolomorphicHalfSpaceRing F) {d : ℕ}
    (fb : Fin d → HolomorphicHalfSpaceRing F) :
    IsOpen {z : Fin (Fintype.card (InfinitePlace F)) → ℂ | z ∈ halfSpaceFinSet F ∧
        f₀.1 (halfSpaceOfFin z) ≠ 0} ∧
      DifferentiableOn ℂ (fun z (k : Fin d) ↦ (fb k).1 (halfSpaceOfFin z) /
        f₀.1 (halfSpaceOfFin z)) {z | z ∈ halfSpaceFinSet F ∧ f₀.1 (halfSpaceOfFin z) ≠ 0} := by
  refine ⟨?_, fun z hz ↦ DifferentiableAt.differentiableWithinAt
    (differentiableAt_pi.mpr fun k ↦ ?_)⟩
  · exact ((continuous_of_holomorphicHalfSpaceRing f₀).comp_continuousOn
      continuousOn_halfSpaceOfFin).isOpen_inter_preimage isOpen_halfSpaceFinSet isOpen_ne
  · exact ((analyticAt_comp_halfSpaceOfFin (fb k) hz.1).div
      (analyticAt_comp_halfSpaceOfFin f₀ hz.1) hz.2).differentiableAt

omit [NumberField.IsTotallyReal F] in
theorem exists_apply_ne_zero_of_ne_zero {f₀ : HolomorphicHalfSpaceRing F} (h : f₀ ≠ 0) :
    ∃ τ : HilbertHalfSpace F, f₀.1 τ ≠ 0 := by
  by_contra hall
  push Not at hall
  exact h (Subtype.ext (funext hall))

/-- **Exact dimension (item (a)), abstract form:** a cone Noether normalization of a tuple `θ`
whose projective point has countable fibres has dimension `d ≥ g = [F : ℚ]`. -/
theorem card_infinitePlace_le_of_isNoetherNormalization (θ : ι → HolomorphicHalfSpaceRing F)
    {d : ℕ} {Λ : Fin (d + 1) → ι → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)))
    (hΛ0 : ∑ a, Λ 0 a • θ a ≠ 0)
    (hfib : ∀ τ₀ : HilbertHalfSpace F, {τ : HilbertHalfSpace F |
      ∀ a b, (θ a).1 τ * (θ b).1 τ₀ = (θ b).1 τ * (θ a).1 τ₀}.Countable) :
    Fintype.card (InfinitePlace F) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hU, hφ⟩ := isOpen_and_differentiableOn_ratio (∑ a, Λ 0 a • θ a)
    (fun k : Fin d ↦ ∑ a, Λ k.succ a • θ a)
  obtain ⟨τ, hτ⟩ := exists_apply_ne_zero_of_ne_zero hΛ0
  have hne : {z : Fin (Fintype.card (InfinitePlace F)) → ℂ | z ∈ halfSpaceFinSet F ∧
      (∑ a, Λ 0 a • θ a).1 (halfSpaceOfFin z) ≠ 0}.Nonempty :=
    ⟨finOfHalfSpace τ, finOfHalfSpace_mem τ, by rwa [halfSpaceOfFin_finOfHalfSpace]⟩
  obtain ⟨c, hc⟩ := exists_not_countable_fiber_of_lt hlt hU hne hφ
  exact hc ((countable_ratio_fiber θ hNN hΛ0 hfib c).mono
    (by rintro z ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩))

/-- **Generic immersion:** for a cone Noether normalization of dimension `g = [F : ℚ]` of a tuple
`θ` whose projective point has countable fibres, the Jacobian of the Noether coordinates
`x = f / f₀` is invertible at some point of `{f₀ ≠ 0}`. -/
theorem exists_hasFDerivAt_equiv_of_isNoetherNormalization (θ : ι → HolomorphicHalfSpaceRing F)
    {Λ : Fin (Fintype.card (InfinitePlace F) + 1) → ι → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)))
    (hΛ0 : ∑ a, Λ 0 a • θ a ≠ 0)
    (hfib : ∀ τ₀ : HilbertHalfSpace F, {τ : HilbertHalfSpace F |
      ∀ a b, (θ a).1 τ * (θ b).1 τ₀ = (θ b).1 τ * (θ a).1 τ₀}.Countable) :
    ∃ τ₁ : HilbertHalfSpace F, (∑ a, Λ 0 a • θ a).1 τ₁ ≠ 0 ∧
      ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
          (Fin (Fintype.card (InfinitePlace F)) → ℂ),
        HasFDerivAt (fun z (k : Fin (Fintype.card (InfinitePlace F))) ↦
          (∑ a, Λ k.succ a • θ a).1 (halfSpaceOfFin z) /
            (∑ a, Λ 0 a • θ a).1 (halfSpaceOfFin z)) (D : _ →L[ℂ] _) (finOfHalfSpace τ₁) := by
  obtain ⟨hU, hφ⟩ := isOpen_and_differentiableOn_ratio (∑ a, Λ 0 a • θ a)
    (fun k : Fin (Fintype.card (InfinitePlace F)) ↦ ∑ a, Λ k.succ a • θ a)
  obtain ⟨τ, hτ⟩ := exists_apply_ne_zero_of_ne_zero hΛ0
  have hne : {z : Fin (Fintype.card (InfinitePlace F)) → ℂ | z ∈ halfSpaceFinSet F ∧
      (∑ a, Λ 0 a • θ a).1 (halfSpaceOfFin z) ≠ 0}.Nonempty :=
    ⟨finOfHalfSpace τ, finOfHalfSpace_mem τ, by rwa [halfSpaceOfFin_finOfHalfSpace]⟩
  obtain ⟨q, hq, D, hD⟩ := exists_hasFDerivAt_equiv_of_countable_fibers hU hne hφ fun c ↦
    (countable_ratio_fiber θ hNN hΛ0 hfib c).mono
    (by rintro z ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩)
  refine ⟨halfSpaceOfFin q, hq.2, D, ?_⟩
  rw [finOfHalfSpace_halfSpaceOfFin hq.1]
  exact hD

end Lib.HilbertModularForms.Silliman.Rationality
