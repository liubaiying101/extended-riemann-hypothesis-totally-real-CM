module

public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing

/-!
# Algebraic Dependence, Noether Normalization and Bad-Locus Polynomials for Subgroup Forms

Subgroup variants (`ClassicalSubgroupForms Γ`) of the algebraic inputs of the complex GAGA engine:

1. `HasSubpolyGrowth Γ`: finite-dimensionality and `o(N^{g+1})` growth of `ClassicalSubgroupForms Γ`
   (`hasSubpolyGrowth_of_commutator_le` for subgroups of `GammaPrincipal P 𝔪 c`).
2. `exists_algDep_classicalSubgroup`: any ratio `num / f₀^r` of `Γ`-forms is algebraic over
   `ℂ(f_1/f₀, …, f_g/f₀)`.
3. `card_le_of_algIndep_classicalSubgroup` & `exists_noetherNorm_classicalSubgroup`: cone Noether
   normalization of a tuple of weight-`w` `Γ`-forms with `d ≤ [F : ℚ]`.
4. `exists_badLocus_poly_classicalSubgroup`: for a nonzero `Γ`-form `δ` of weight `r * w`, a
   nonzero polynomial `B` with `B(f_basis(τ) / f₀(τ)) = 0` whenever `δ(τ) = 0` and `f₀(τ) ≠ 0`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter MvPolynomial NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `ClassicalSubgroupForms Γ` is finite-dimensional in every weight with `o(N^{g+1})` growth. -/
structure HasSubpolyGrowth (Γ : Subgroup (GL (Fin 2) F)) : Prop where
  finiteDim : ∀ k : ℤ, FiniteDimensional ℂ (ClassicalSubgroupForms Γ k)
  isLittleO : (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalSubgroupForms Γ (N : ℤ)) : ℝ)) =o[atTop]
    fun N : ℕ ↦ (N : ℝ) ^ (Fintype.card (InfinitePlace F) + 1)

theorem hasSubpolyGrowth_of_commutator_le (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {Γ₁ Γ : Subgroup (GL (Fin 2) F)}
    (hΓ₁G : Γ₁ ≤ GammaPrincipal P 𝔪 c) [(Γ₁.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    (hcomm : ∀ g ∈ GammaPrincipal P 𝔪 c, ∀ h ∈ GammaPrincipal P 𝔪 c, g * h * g⁻¹ * h⁻¹ ∈ Γ₁)
    (hΓ : Γ₁ ≤ Γ) : HasSubpolyGrowth Γ :=
  ⟨(finiteDimensional_and_isLittleO_of_commutator_le P 𝔪 c hΓ₁G hcomm hΓ).1,
    (finiteDimensional_and_isLittleO_of_commutator_le P 𝔪 c hΓ₁G hcomm hΓ).2⟩

theorem HasSubpolyGrowth.anti {Γ₁ Γ₂ : Subgroup (GL (Fin 2) F)} (h : HasSubpolyGrowth Γ₁)
    (hle : Γ₁ ≤ Γ₂) : HasSubpolyGrowth Γ₂ := by
  have hfin (k : ℤ) : FiniteDimensional ℂ (ClassicalSubgroupForms Γ₂ k) :=
    have := h.finiteDim k
    Submodule.finiteDimensional_of_le (classicalSubgroupForms_anti hle k)
  refine ⟨hfin, IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun N ↦ ?_))
    h.isLittleO⟩
  have := h.finiteDim (N : ℤ)
  rw [Real.norm_natCast, Real.norm_natCast, one_mul]
  exact_mod_cast Submodule.finrank_mono (classicalSubgroupForms_anti hle (N : ℤ))

/-- **Algebraic dependence for subgroup forms:** any weight-`rw` quotient `num / f₀^r` of
`Γ`-forms is algebraically dependent over `ℂ(f_1/f₀, …, f_g/f₀)`. -/
theorem exists_algDep_classicalSubgroup {Γ : Subgroup (GL (Fin 2) F)} (h : HasSubpolyGrowth Γ)
    {w r : ℕ} (hw : 0 < w) (hr : 0 < r) {f₀ num : HolomorphicHalfSpaceRing F}
    (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ (w : ℤ)) (hf₀_ne : f₀ ≠ 0)
    (f : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (hf : ∀ i, f i ∈ classicalSubgroupSubmodule Γ (w : ℤ))
    (hnum : num ∈ classicalSubgroupSubmodule Γ ((r * w : ℕ) : ℤ)) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ Q : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X], Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f i) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
        (algebraMap (HolomorphicHalfSpaceRing F) _ num /
          algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r)) = 0 :=
  exists_algDep_of_subpoly_dim (subgroupGradedModularRing Γ h.finiteDim h.isLittleO) hw hr hf₀
    hf₀_ne f hf hnum

/-- Upper bound `d ≤ [F : ℚ]` for any algebraically independent tuple of equal-weight ratios of
`Γ`-forms. -/
theorem card_le_of_algIndep_classicalSubgroup {Γ : Subgroup (GL (Fin 2) F)}
    (h : HasSubpolyGrowth Γ) {w : ℕ} (hw : 0 < w) {d : ℕ}
    (f₀ : HolomorphicHalfSpaceRing F) (hf₀_mem : f₀ ∈ classicalSubgroupSubmodule Γ (w : ℤ))
    (hf₀_ne : f₀ ≠ 0) (f : Fin d → HolomorphicHalfSpaceRing F)
    (hf_mem : ∀ j, f j ∈ classicalSubgroupSubmodule Γ (w : ℤ))
    (hind :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.aeval (R := ℂ)
        (fun j : Fin d ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (f j) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀))) :
    d ≤ Fintype.card (InfinitePlace F) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let g := Fintype.card (InfinitePlace F)
  by_contra hlt
  have hgd : g < d := Nat.lt_of_not_le hlt
  let emb : Fin g → Fin d := fun j ↦ ⟨j.1, j.2.trans hgd⟩
  let lastIdx : Fin d := ⟨g, hgd⟩
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := exists_algDep_classicalSubgroup h hw one_pos hf₀_mem hf₀_ne
    (fun j ↦ f (emb j)) (fun j ↦ hf_mem (emb j)) (by simpa [one_mul] using hf_mem lastIdx)
  let x : Fin d → FractionRing (HolomorphicHalfSpaceRing F) := fun j ↦
    algebraMap (HolomorphicHalfSpaceRing F) _ (f j) / algebraMap (HolomorphicHalfSpaceRing F) _ f₀
  let mapEmb : MvPolynomial (Fin g) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ := MvPolynomial.rename emb
  let P_mv : MvPolynomial (Fin d) ℂ := Q.eval₂ mapEmb.toRingHom (MvPolynomial.X lastIdx)
  have hP_eval : MvPolynomial.aeval x P_mv = 0 := by
    have hcomp : (MvPolynomial.aeval x).toRingHom.comp mapEmb.toRingHom =
        MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun j ↦ x (emb j)) := by
      ext j <;> simp [mapEmb]
    have h2 : MvPolynomial.aeval x P_mv =
        Q.eval₂ ((MvPolynomial.aeval x).toRingHom.comp mapEmb.toRingHom) (x lastIdx) := by
      change (MvPolynomial.aeval x).toRingHom
        (Q.eval₂ mapEmb.toRingHom (MvPolynomial.X lastIdx)) = _
      rw [Polynomial.hom_eval₂]; simp
    rw [h2, hcomp]; simpa [x, pow_one] using hQ_eval
  have hP_zero : P_mv = 0 := hind (hP_eval.trans (map_zero _).symm)
  let retract : MvPolynomial (Fin d) ℂ →ₐ[ℂ] (MvPolynomial (Fin g) ℂ)[X] :=
    MvPolynomial.aeval fun j : Fin d ↦
      if h : j.1 < g then Polynomial.C (MvPolynomial.X ⟨j.1, h⟩)
      else if j = lastIdx then Polynomial.X else 0
  have hret_emb : retract.toRingHom.comp mapEmb.toRingHom = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [retract, mapEmb]
    · intro j; simp [retract, mapEmb, emb, j.2]
  have hret_last : retract (MvPolynomial.X lastIdx) = Polynomial.X := by
    simp [retract, lastIdx]
  have hret_P : retract P_mv = Q := by
    change retract.toRingHom (Q.eval₂ mapEmb.toRingHom (MvPolynomial.X lastIdx)) = Q
    rw [Polynomial.hom_eval₂, hret_emb,
      show retract.toRingHom (MvPolynomial.X lastIdx) = Polynomial.X from hret_last,
      Polynomial.eval₂_C_X]
  exact hQ_ne (by rw [← hret_P, hP_zero, map_zero])

/-- Char-0 cone Noether normalization of a nonzero finite tuple of weight-`w` `Γ`-forms:
linear combinations `f₀, f_basis` of weight `w` with `d ≤ [F : ℚ]`, `f₀ ≠ 0`, algebraically
independent ratios `f_basis j / f₀`, and the underlying `IsNoetherNormalization`. -/
theorem exists_noetherNorm_classicalSubgroup {Γ : Subgroup (GL (Fin 2) F)}
    (h : HasSubpolyGrowth Γ) {w : ℕ} (hw : 0 < w) {ι : Type} [Fintype ι]
    (θ : ι → HolomorphicHalfSpaceRing F)
    (hθ_mem : ∀ i, θ i ∈ classicalSubgroupSubmodule Γ (w : ℤ)) (hθ_ne : ∃ i, θ i ≠ 0) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let L := FractionRing (HolomorphicHalfSpaceRing F)
    ∃ (d : ℕ) (Λ : Fin (d + 1) → ι → ℂ),
      d ≤ Fintype.card (InfinitePlace F) ∧
      (∑ i : ι, Λ 0 i • θ i) ≠ 0 ∧
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F) L (θ i)) ∧
      Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j : Fin d ↦
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ i : ι, Λ j.succ i • θ i) /
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ i : ι, Λ 0 i • θ i))) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ _ L
  have hemb_inj : Function.Injective emb := IsFractionRing.injective _ L
  let g : ι → L := fun i ↦ emb (θ i)
  have hg_ne : g ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hθ_ne
    intro h0; exact hi₀ (hemb_inj ((congrFun h0 i₀).trans (map_zero emb).symm))
  obtain ⟨d, Λ, hΛ0, hNN⟩ := TauCeti.exists_isNoetherNormalization_of_charZero.{0} (k := ℂ) hg_ne
  have hNN1 := hNN 1 one_ne_zero; rw [one_smul] at hNN1
  have hlin (j : Fin (d + 1)) : ∑ i : ι, Λ j i • g i = emb (∑ i : ι, Λ j i • θ i) := by
    simp [g, map_sum, map_smul]
  have hf0_ne : (∑ i : ι, Λ 0 i • θ i) ≠ 0 := fun h0 ↦ hΛ0 (by rw [hlin 0, h0, map_zero])
  have hf_mem (j : Fin (d + 1)) :
      (∑ i : ι, Λ j i • θ i) ∈ classicalSubgroupSubmodule Γ (w : ℤ) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hθ_mem i)
  have hind : Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j : Fin d ↦
      emb (∑ i : ι, Λ j.succ i • θ i) / emb (∑ i : ι, Λ 0 i • θ i))) := by
    simpa only [hlin] using algIndep_ratios_of_isNoetherNormalization hNN1 hΛ0
  exact ⟨d, Λ, card_le_of_algIndep_classicalSubgroup h hw (∑ i : ι, Λ 0 i • θ i) (hf_mem 0)
    hf0_ne (fun j ↦ ∑ i : ι, Λ j.succ i • θ i) (fun j ↦ hf_mem j.succ) hind, hf0_ne, hNN1, hind⟩

/-- **Bad-locus polynomial:** for a nonzero `Γ`-form `δ` of weight `r * w` there is a nonzero
polynomial `B` in the ratios `x_k = f_basis k / f₀` vanishing at `x(τ)` for every zero `τ` of `δ`
with `f₀(τ) ≠ 0` (constant term of an algebraic dependence of `δ / f₀^r` over `ℂ(x)`). -/
theorem exists_badLocus_poly_classicalSubgroup {Γ : Subgroup (GL (Fin 2) F)}
    (h : HasSubpolyGrowth Γ) {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    {f₀ δ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ (w : ℤ))
    (hf₀_ne : f₀ ≠ 0)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (hf : ∀ i, f_basis i ∈ classicalSubgroupSubmodule Γ (w : ℤ))
    (hδ : δ ∈ classicalSubgroupSubmodule Γ ((r * w : ℕ) : ℤ)) (hδ_ne : δ ≠ 0) :
    ∃ B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ, B ≠ 0 ∧
      ∀ τ : HilbertHalfSpace F, f₀.1 τ ≠ 0 → δ.1 τ = 0 →
        MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B = 0 := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := exists_algDep_classicalSubgroup h hw hr hf₀ hf₀_ne f_basis hf hδ
  obtain ⟨Q', hQ_eq, hQ'_dvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ_ne 0
  rw [map_zero, sub_zero] at hQ_eq hQ'_dvd
  have hc0 : Q'.coeff 0 ≠ 0 := fun h0 ↦ hQ'_dvd (Polynomial.X_dvd_iff.mpr h0)
  have hu_ne : algebraMap (HolomorphicHalfSpaceRing F)
      (FractionRing (HolomorphicHalfSpaceRing F)) δ /
      algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r) ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hδ_ne)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero r hf₀_ne))
  rw [hQ_eq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hQ_eval
  have hQ'_eval := (mul_eq_zero.mp hQ_eval).resolve_left (pow_ne_zero _ hu_ne)
  refine ⟨Q'.coeff 0, hc0, fun τ hτ hδτ ↦ ?_⟩
  have hev := eval_algDep_at_halfSpace hf₀_ne hQ'_eval hτ
    (x := fun k ↦ (f_basis k).1 τ / f₀.1 τ) (fun k ↦ (div_mul_cancel₀ _ hτ).symm)
  rw [hδτ, zero_div, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev
  exact hev

end Lib.HilbertModularForms.Silliman.Rationality
