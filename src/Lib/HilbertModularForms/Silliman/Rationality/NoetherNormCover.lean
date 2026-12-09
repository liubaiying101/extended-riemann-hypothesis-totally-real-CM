module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cone Noether Normalization, Algebraic Independence of Ratios, and Primitive Minimal Polynomial `R`

Provides the char-0 algebraic Noether-normalization and primitive-element layer feeding
`S3ComplexModelData`:
1. `algIndep_ratios_of_isNoetherNormalization`: de-homogenizing a cone Noether normalization
   `Λ : Fin (d + 1) → ι → k` yields `d` algebraically independent ratios `x_j = Λ_{j+1}(g) / Λ_0(g)`.
2. `isIntegral_ratio_of_isNoetherNormalization`: every coordinate ratio `g i / Λ_0(g)` is integral
   over `k[x_1, ..., x_d]`.
3. `card_le_of_algIndep_classicalPrincipal` & `exists_noetherNorm_classicalPrincipal`: for any
   nonzero finite tuple of weight-`w` forms in `classicalPrincipalSubmodule P w 𝔪 c`, cone Noether
   normalization produces `f₀, f_basis` in `classicalPrincipalSubmodule P w 𝔪 c` with `d ≤ [F : ℚ]`.
4. `exists_primitive_monic_separable_poly`: for any finite field extension `K_Y` of
   `K_x = Frac(MvPolynomial (Fin g) ℂ)` (char 0), clears denominators of `Field.exists_primitive_element`
   to produce an integral primitive element `αAlg : K_Y` and a monic polynomial
   `R : (MvPolynomial (Fin g) ℂ)[X]` whose image in `K_x[X]` is `minpoly K_x αAlg` (irreducible,
   separable, `0 < R.natDegree`).
-/

@[expose] public section

noncomputable section

open Complex MvPolynomial NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial

namespace Lib.HilbertModularForms.Silliman.Rationality

section ConeDehomogenize

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι]

/-- Prepend a leading exponent `e₀` to `m : Fin d →₀ ℕ`. -/
def consFinsupp {d : ℕ} (e₀ : ℕ) (m : Fin d →₀ ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons e₀ (fun j : Fin d ↦ m j))

private lemma consFinsupp_zero {d : ℕ} (e₀ : ℕ) (m : Fin d →₀ ℕ) : consFinsupp e₀ m 0 = e₀ := by simp [consFinsupp]
private lemma consFinsupp_succ {d : ℕ} (e₀ : ℕ) (m : Fin d →₀ ℕ) (j : Fin d) : consFinsupp e₀ m j.succ = m j := by simp [consFinsupp]

private lemma consFinsupp_sum {d : ℕ} (e₀ : ℕ) (m : Fin d →₀ ℕ) :
    (consFinsupp e₀ m).sum (fun _ n ↦ n) = e₀ + m.sum (fun _ n ↦ n) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ]
  simp [consFinsupp_zero, consFinsupp_succ]

private lemma consFinsupp_injective {d D : ℕ} {m₁ m₂ : Fin d →₀ ℕ}
    (h : consFinsupp (D - m₁.sum fun _ n ↦ n) m₁ = consFinsupp (D - m₂.sum fun _ n ↦ n) m₂) : m₁ = m₂ := by
  ext j; simpa [consFinsupp_succ] using congrFun (congrArg DFunLike.coe h) j.succ

/-- Degree-`D` homogenization of `P : MvPolynomial (Fin d) k` (`P.totalDegree ≤ D`). -/
def homogenizePoly {d : ℕ} (D : ℕ) (P : MvPolynomial (Fin d) k) : MvPolynomial (Fin (d + 1)) k :=
  ∑ m ∈ P.support, MvPolynomial.monomial (consFinsupp (D - m.sum fun _ n ↦ n) m) (P.coeff m)

private lemma homogenizePoly_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin d) k} {D : ℕ}
    (hD : P.totalDegree ≤ D) : (homogenizePoly D P).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm s hs ↦ ?_
  rw [MvPolynomial.coeff_monomial] at hs; split_ifs at hs with h
  · subst h
    have hm_le : m.sum (fun _ n ↦ n) ≤ D := (Finset.le_sup (f := fun t : Fin d →₀ ℕ ↦ t.sum fun _ n ↦ n) hm).trans hD
    rw [show (Finsupp.weight 1) (consFinsupp (D - m.sum fun _ n ↦ n) m) =
        (consFinsupp (D - m.sum fun _ n ↦ n) m).sum (fun _ n ↦ n) by simp [Finsupp.weight_apply],
      consFinsupp_sum, Nat.sub_add_cancel hm_le]
  · exact (hs rfl).elim

private lemma homogenizePoly_eq_zero_iff {d : ℕ} {P : MvPolynomial (Fin d) k} {D : ℕ} :
    homogenizePoly D P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ MvPolynomial.ext _ _ fun m ↦ ?_, fun h ↦ by simp [homogenizePoly, h]⟩
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hm : m ∈ P.support
  · have hc := congrArg (fun q : MvPolynomial (Fin (d + 1)) k ↦
      q.coeff (consFinsupp (D - m.sum fun _ n ↦ n) m)) h
    rw [AddMonoidAlgebra.coeff_zero, homogenizePoly, MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hc
    · simpa [MvPolynomial.coeff_monomial] using hc
    · intro m' _ hne; rw [MvPolynomial.coeff_monomial]; exact ite_eq_right_iff.mpr fun heq ↦ (hne (consFinsupp_injective heq)).elim
    · intro hnot; exact absurd hm hnot
  · exact MvPolynomial.notMem_support_iff.mp hm

private lemma aeval_homogenizePoly {d : ℕ} {P : MvPolynomial (Fin d) k} {D : ℕ}
    (hD : P.totalDegree ≤ D) {y : Fin (d + 1) → L} (hy0 : y 0 ≠ 0) :
    MvPolynomial.aeval y (homogenizePoly D P) =
      y 0 ^ D * MvPolynomial.aeval (fun j : Fin d ↦ y j.succ / y 0) P := by
  unfold homogenizePoly
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m.sum (fun _ n ↦ n) ≤ D :=
    (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ n ↦ n) hm).trans hD
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_succ]
  simp only [consFinsupp_zero, consFinsupp_succ, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ j : Fin d, m j = m.sum (fun _ n ↦ n) :=
    (Finsupp.sum_fintype m (fun _ n ↦ n) (fun _ ↦ rfl)).symm
  rw [hsum]
  have hpow : y 0 ^ (D - m.sum fun _ n ↦ n) * y 0 ^ (m.sum fun _ n ↦ n) = y 0 ^ D := by
    rw [← pow_add, Nat.sub_add_cancel hm_le]
  have hne : y 0 ^ (m.sum fun _ n ↦ n) ≠ 0 := pow_ne_zero _ hy0
  field_simp [hne]; rw [← hpow]; ring

/-- **De-homogenized algebraic independence:** from a cone Noether normalization `Λ` of `g` with
`y_0 = ∑ i, Λ 0 i • g i ≠ 0`, the `d` ratios `x_j = Λ_{j+1}(g) / Λ_0(g)` are algebraically
independent over `k`. -/
theorem algIndep_ratios_of_isNoetherNormalization {d : ℕ} {Λ : Fin (d + 1) → ι → k} {g : ι → L}
    (hNN : TauCeti.IsNoetherNormalization.{0} k Λ g)
    (hy0 : ∑ i : ι, Λ 0 i • g i ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := k)
      (fun j : Fin d ↦ (∑ i : ι, Λ j.succ i • g i) / (∑ i : ι, Λ 0 i • g i))) := by
  let y : Fin (d + 1) → L := fun j ↦ ∑ i : ι, Λ j i • g i
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hhom : MvPolynomial.aeval y (homogenizePoly P.totalDegree P) = 0 := by
    rw [aeval_homogenizePoly le_rfl hy0, hP, mul_zero]
  exact homogenizePoly_eq_zero_iff.mp
    ((TauCeti.isNoetherNormalization_iff.mp hNN).1 _ _ (homogenizePoly_isHomogeneous le_rfl) hhom)

/-- **Integrality of coordinate ratios:** every `g i / Λ_0(g)` is integral over `k[x_1, ..., x_d]`. -/
theorem isIntegral_ratio_of_isNoetherNormalization {d : ℕ} {Λ : Fin (d + 1) → ι → k} {g : ι → L}
    (hNN : TauCeti.IsNoetherNormalization.{0} k Λ g)
    (hy0 : ∑ i : ι, Λ 0 i • g i ≠ 0) :
    let y₀ : L := ∑ i : ι, Λ 0 i • g i
    let x : Fin d → L := fun j ↦ (∑ i : ι, Λ j.succ i • g i) / y₀
    ∀ i : ι, IsIntegral (Algebra.adjoin k (Set.range x)) (g i / y₀) := by
  intro y₀ x i
  let v : ι → L := y₀⁻¹ • g
  have hv_cone : TauCeti.LiesOnCone k g v :=
    (TauCeti.liesOnCone_smul_right_iff (inv_ne_zero hy0).isUnit).mpr (TauCeti.liesOnCone_refl g)
  have hS : ∀ j : Fin (d + 1), ∑ l : ι, Λ j l • v l ∈ Algebra.adjoin k (Set.range x) := by
    intro j
    have hval : ∑ l : ι, Λ j l • v l = (∑ l : ι, Λ j l • g l) / y₀ := by
      have hterm (l : ι) : Λ j l • v l = (Λ j l • g l) * y₀⁻¹ := by
        dsimp only [v]
        rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hval]
    cases j using Fin.cases with
    | zero => rw [div_self hy0]; exact one_mem _
    | succ j' => exact Algebra.subset_adjoin ⟨j', rfl⟩
  have hint := (TauCeti.isNoetherNormalization_iff.mp hNN).2 L v hv_cone
    (Algebra.adjoin k (Set.range x)) hS i
  simpa [v, div_eq_mul_inv, mul_comm] using hint

end ConeDehomogenize

section ClassicalFormsNoetherNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Upper bound `d ≤ [F : ℚ]` for any algebraically independent tuple of equal-weight ratios in
`classicalPrincipalSubmodule P w 𝔪 c` (via `SturmPrincipal` + `exists_algDep_of_subpoly_dim`). -/
theorem card_le_of_algIndep_classicalPrincipal (P : PolarizationData F) {w : ℕ} (hw : 0 < w)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {d : ℕ}
    (f₀ : HolomorphicHalfSpaceRing F) (hf₀_mem : f₀ ∈ classicalPrincipalSubmodule P w 𝔪 c)
    (hf₀_ne : f₀ ≠ 0) (f : Fin d → HolomorphicHalfSpaceRing F)
    (hf_mem : ∀ j, f j ∈ classicalPrincipalSubmodule P w 𝔪 c)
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
  let G : GradedModularRing g :=
    { Ring := HolomorphicHalfSpaceRing F
      isDomain := isDomain_holomorphicHalfSpaceRing
      M := fun j ↦ classicalPrincipalSubmodule P j 𝔪 c
      one_mem := classicalPrincipalForms_one_mem P 𝔪 c
      mul_mem := fun hx hy ↦ classicalPrincipalForms_mul_mem P hx hy
      finiteDim := fun N ↦ by
        have := finiteDimensional_classicalPrincipalForms P (N : ℤ) 𝔪 c
        let eqv : classicalPrincipalSubmodule P (N : ℤ) 𝔪 c ≃ₗ[ℂ]
            ClassicalPrincipalForms P (N : ℤ) 𝔪 c :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.1.2⟩, y.2⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact eqv.symm.finiteDimensional
      dim_subpoly := by
        simpa [finrank_classicalPrincipalSubmodule_eq] using
          finrank_classicalPrincipalForms_isLittleO P 𝔪 c }
  let emb : Fin g → Fin d := fun j ↦ ⟨j.1, j.2.trans hgd⟩
  let lastIdx : Fin d := ⟨g, hgd⟩
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := exists_algDep_of_subpoly_dim G hw one_pos hf₀_mem hf₀_ne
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
      change (MvPolynomial.aeval x).toRingHom (Q.eval₂ mapEmb.toRingHom (MvPolynomial.X lastIdx)) = _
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
    rw [Polynomial.hom_eval₂, hret_emb, show retract.toRingHom (MvPolynomial.X lastIdx) = Polynomial.X from hret_last,
      Polynomial.eval₂_C_X]
  exact hQ_ne (by rw [← hret_P, hP_zero, map_zero])

/-- Apply char-0 cone Noether normalization to any nonzero finite tuple of weight-`w` forms in
`classicalPrincipalSubmodule P w 𝔪 c`, producing linear combinations `f₀, f_basis` in
`classicalPrincipalSubmodule P w 𝔪 c` with `d ≤ [F : ℚ]`, `f₀ ≠ 0`, and algebraically independent
ratios `f_basis j / f₀`. -/
theorem exists_noetherNorm_classicalPrincipal (P : PolarizationData F) {w : ℕ} (hw : 0 < w)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) {ι : Type} [Fintype ι]
    (θ : ι → HolomorphicHalfSpaceRing F)
    (hθ_mem : ∀ i, θ i ∈ classicalPrincipalSubmodule P w 𝔪 c) (hθ_ne : ∃ i, θ i ≠ 0) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let L := FractionRing (HolomorphicHalfSpaceRing F)
    ∃ (d : ℕ) (Λ : Fin (d + 1) → ι → ℂ),
      d ≤ Fintype.card (InfinitePlace F) ∧
      (∑ i : ι, Λ 0 i • θ i) ≠ 0 ∧
      (∀ j : Fin (d + 1), (∑ i : ι, Λ j i • θ i) ∈ classicalPrincipalSubmodule P w 𝔪 c) ∧
      Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j : Fin d ↦
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ i : ι, Λ j.succ i • θ i) /
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ i : ι, Λ 0 i • θ i))) ∧
      (∀ i : ι, IsIntegral (Algebra.adjoin ℂ (Set.range (fun j : Fin d ↦
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ l : ι, Λ j.succ l • θ l) /
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ l : ι, Λ 0 l • θ l))))
        (algebraMap (HolomorphicHalfSpaceRing F) L (θ i) /
          algebraMap (HolomorphicHalfSpaceRing F) L (∑ l : ι, Λ 0 l • θ l))) := by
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
  have hf_mem (j : Fin (d + 1)) : (∑ i : ι, Λ j i • θ i) ∈ classicalPrincipalSubmodule P w 𝔪 c :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hθ_mem i)
  have hind : Function.Injective (MvPolynomial.aeval (R := ℂ) (fun j : Fin d ↦
      emb (∑ i : ι, Λ j.succ i • θ i) / emb (∑ i : ι, Λ 0 i • θ i))) := by
    simpa only [hlin] using algIndep_ratios_of_isNoetherNormalization hNN1 hΛ0
  have hd_le : d ≤ Fintype.card (InfinitePlace F) :=
    card_le_of_algIndep_classicalPrincipal P hw 𝔪 c (∑ i : ι, Λ 0 i • θ i) (hf_mem 0) hf0_ne
      (fun j ↦ ∑ i : ι, Λ j.succ i • θ i) (fun j ↦ hf_mem j.succ) hind
  have hrange : (fun j : Fin d ↦ (∑ i : ι, Λ j.succ i • g i) / (∑ i : ι, Λ 0 i • g i)) =
      fun j : Fin d ↦ algebraMap (HolomorphicHalfSpaceRing F) L (∑ l : ι, Λ j.succ l • θ l) /
        algebraMap (HolomorphicHalfSpaceRing F) L (∑ l : ι, Λ 0 l • θ l) :=
    funext fun j ↦ by rw [hlin j.succ, hlin 0]; rfl
  exact ⟨d, Λ, hd_le, hf0_ne, hf_mem, hind, fun i ↦ by
    have hi := isIntegral_ratio_of_isNoetherNormalization hNN1 hΛ0 i; rwa [hrange, hlin 0] at hi⟩

end ClassicalFormsNoetherNorm

section PrimitiveElementPoly

/-- **Cleared-denominator monic irreducible separable minimal polynomial `R`:**
for any finite field extension `K_Y` of `K_x = Frac(MvPolynomial (Fin g) ℂ)` (char 0), clears
denominators of `Field.exists_primitive_element` to produce an integral primitive element
`αAlg : K_Y` and a monic `R : (MvPolynomial (Fin g) ℂ)[X]` of degree `e > 0` whose image in `K_x[X]`
is `minpoly K_x αAlg` (irreducible and separable), with `K_x⟮αAlg⟯ = ⊤`. -/
theorem exists_primitive_monic_separable_poly {g : ℕ} {K_Y : Type*} [Field K_Y]
    [Algebra (FractionRing (MvPolynomial (Fin g) ℂ)) K_Y]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin g) ℂ)) K_Y] :
    let A := MvPolynomial (Fin g) ℂ
    let K_x := FractionRing A
    ∃ (e : ℕ) (αAlg : K_Y) (R : A[X]),
      0 < e ∧ R.Monic ∧ R.natDegree = e ∧
      R.map (algebraMap A K_x) = minpoly K_x αAlg ∧
      Irreducible (R.map (algebraMap A K_x)) ∧
      (R.map (algebraMap A K_x)).Separable ∧
      IntermediateField.adjoin K_x ({αAlg} : Set K_Y) = ⊤ := by
  let A := MvPolynomial (Fin g) ℂ; let K_x := FractionRing A
  have _ : CharZero A := charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin g) ℂ)
  have _ : CharZero K_x := charZero_of_injective_algebraMap (IsFractionRing.injective A K_x)
  have _ : Algebra.IsSeparable K_x K_Y := inferInstance
  obtain ⟨α₀, hα₀_prim⟩ := Field.exists_primitive_element K_x K_Y
  let p₀ : K_x[X] := minpoly K_x α₀
  have hp₀_monic : p₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α₀)
  have hp₀_deg : 0 < p₀.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α₀)
  have hdenom : ∀ k ∈ Finset.range (p₀.natDegree + 1),
      ∃ (num den : A), den ≠ 0 ∧ p₀.coeff k = algebraMap A K_x num / algebraMap A K_x den :=
    fun k _ ↦ let ⟨num, den, hden, heq⟩ := IsFractionRing.div_surjective (A := A) (p₀.coeff k)
      ⟨num, den, nonZeroDivisors.ne_zero hden, heq.symm⟩
  choose num den hden_ne hcoeff using hdenom
  let D : A := ∏ k ∈ Finset.range (p₀.natDegree + 1),
    if hk : k ∈ Finset.range (p₀.natDegree + 1) then den k hk else 1
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦ by simp only [hk, ↓reduceDIte]; exact hden_ne k hk
  have hD_K_ne : algebraMap A K_x D ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K_x) (IsFractionRing.injective A K_x)).mpr hD_ne
  let αAlg : K_Y := algebraMap A K_x D • α₀
  have hD_dvd_coeff (k : ℕ) (hk : k ∈ Finset.range (p₀.natDegree + 1)) :
      ∃ c : A, algebraMap A K_x c = algebraMap A K_x D * p₀.coeff k := by
    let rem : A := ∏ j ∈ (Finset.range (p₀.natDegree + 1)).erase k,
      if hj : j ∈ Finset.range (p₀.natDegree + 1) then den j hj else 1
    have hD_fac : D = den k hk * rem := by
      dsimp only [D, rem]; rw [← Finset.mul_prod_erase _ _ hk]; simp [hk]
    refine ⟨num k hk * rem, ?_⟩
    rw [hD_fac, hcoeff k hk, map_mul, map_mul]
    have hdenK : algebraMap A K_x (den k hk) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K_x)).mpr (hden_ne k hk)
    field_simp [hdenK]
  let coeffR (k : ℕ) : A :=
    if hk : k < p₀.natDegree then
      D ^ (p₀.natDegree - 1 - k) * (hD_dvd_coeff k (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).choose
    else if k = p₀.natDegree then 1 else 0
  let R : A[X] := ∑ k ∈ Finset.range (p₀.natDegree + 1), Polynomial.monomial k (coeffR k)
  have hR_coeff (k : ℕ) : R.coeff k = coeffR k := by
    change (Polynomial.lcoeff A k) R = coeffR k; dsimp only [R]; rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k ∈ Finset.range (p₀.natDegree + 1)
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]]
      have hgt : ¬ k < p₀.natDegree ∧ k ≠ p₀.natDegree := by rw [Finset.mem_range] at hk; omega
      simp [coeffR, hgt.1, hgt.2]
  have hR_deg : R.natDegree = p₀.natDegree := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by rw [hR_coeff]; simp [coeffR, not_lt.mpr hk.le, hk.ne'])
    (Polynomial.le_natDegree_of_ne_zero (by rw [hR_coeff]; simp [coeffR]))
  have hR_monic : R.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hR_deg, hR_coeff]; simp [coeffR]
  have hR_map_coeff (k : ℕ) :
      (R.map (algebraMap A K_x)).coeff k = (algebraMap A K_x D) ^ (p₀.natDegree - k) * p₀.coeff k := by
    rw [Polynomial.coeff_map, hR_coeff]; dsimp only [coeffR]
    split_ifs with hk1 hk2
    · rw [map_mul, map_pow, (hD_dvd_coeff k (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk1))).choose_spec,
        ← mul_assoc, ← pow_succ]; congr 2; omega
    · subst hk2; simp [hp₀_monic.coeff_natDegree]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p₀.natDegree < k)]
  have hR_aeval : Polynomial.aeval αAlg (R.map (algebraMap A K_x)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hR_monic.natDegree_map, hR_deg]
    have hterm : ∀ k ∈ Finset.range (p₀.natDegree + 1),
        algebraMap K_x K_Y ((R.map (algebraMap A K_x)).coeff k) * αAlg ^ k =
          (algebraMap K_x K_Y (algebraMap A K_x D)) ^ p₀.natDegree *
            (algebraMap K_x K_Y (p₀.coeff k) * α₀ ^ k) := fun k hk ↦ by
      rw [hR_map_coeff k, map_mul, map_pow, show αAlg ^ k =
        (algebraMap K_x K_Y (algebraMap A K_x D)) ^ k * α₀ ^ k by simp [αAlg, Algebra.smul_def, mul_pow]]
      have hpow : (algebraMap K_x K_Y (algebraMap A K_x D)) ^ (p₀.natDegree - k) *
          (algebraMap K_x K_Y (algebraMap A K_x D)) ^ k =
          (algebraMap K_x K_Y (algebraMap A K_x D)) ^ p₀.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      calc _ = ((algebraMap K_x K_Y (algebraMap A K_x D)) ^ (p₀.natDegree - k) *
                (algebraMap K_x K_Y (algebraMap A K_x D)) ^ k) *
              (algebraMap K_x K_Y (p₀.coeff k) * α₀ ^ k) := by ring
        _ = _ := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show ∑ k ∈ Finset.range (p₀.natDegree + 1), algebraMap K_x K_Y (p₀.coeff k) * α₀ ^ k = 0 by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using minpoly.aeval K_x α₀, mul_zero]
  have hprim_eq : IntermediateField.adjoin K_x ({αAlg} : Set K_Y) = ⊤ := by
    rw [← hα₀_prim]; refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact Subalgebra.smul_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α₀)) _
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff,
        show α₀ = (algebraMap A K_x D)⁻¹ • αAlg by simp [αAlg, smul_smul, inv_mul_cancel₀ hD_K_ne]]
      exact Subalgebra.smul_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton αAlg)) _
  have hdeg_eq : (minpoly K_x αAlg).natDegree = p₀.natDegree := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K_x) αAlg)
    have h2 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K_x) α₀)
    rw [hprim_eq] at h1; rw [hα₀_prim] at h2; exact h1.symm.trans h2
  have hR_eq_min : R.map (algebraMap A K_x) = minpoly K_x αAlg :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral αAlg))
      (hR_monic.map _) (minpoly.dvd K_x αAlg hR_aeval) (by rw [hR_monic.natDegree_map, hR_deg, hdeg_eq])
  exact ⟨p₀.natDegree, αAlg, R, hp₀_deg, hR_monic, hR_deg, hR_eq_min,
    hR_eq_min ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral αAlg),
    hR_eq_min ▸ Algebra.IsSeparable.isSeparable K_x αAlg, hprim_eq⟩

end PrimitiveElementPoly

end Lib.HilbertModularForms.Silliman.Rationality
