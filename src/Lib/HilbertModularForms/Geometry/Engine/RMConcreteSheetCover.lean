module

public import Lib.HilbertModularForms.Geometry.Engine.RMComponentGAGAHelpers
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.Lemma

/-!
# Theta-Null Holomorphic Generators and Polynomial `SheetedCoverData` Builder

1. **Theta-null generators (`ThetaGenerators`)**:
   - `rmLevelThetaCoord_zero_isHolomorphic`: holomorphicity of `τ ↦ rmLevelThetaCoord P e n r τ s 0`
     via `RMThetaHolomorphic.rmLevelThetaCoord_levelLift_scaled_analyticAt_tau`.
   - `exists_rmLevelThetaCoord_pow_eight_ne_zero`: nonvanishing witness from `RMThetaNoCommonZero`.
   - `cosetProd_theta_mem_classicalPrincipalSubmodule`: norm-over-cosets upgrade of any nonzero
     holomorphic `rmThetaCongSubgroup`-invariant function to a nonzero element of
     `classicalPrincipalSubmodule P _ (natIdeal F hM) c`.
2. **Sheeted cover builder (`sheetedCoverData_of_minPoly_and_dep`)**:
   - Constructs `SheetedCoverData g e` from a minimal polynomial `R`, discriminant `Δ`,
     splitting roots `α`, algebraic dependence `Q`, and local sheet holomorphicity via
     `poly_root_poly_bound` and `poly_root_diff_inv_bound` (`RMComponentGAGAHelpers`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section ThetaGenerators

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma rmLevelLift_zero_aux (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (M : ℕ)
    (τ : HilbertHalfSpace F) : rmLevelLift P e M τ 0 = 0 := by
  simp only [rmLevelLift]
  ext w
  simp [rmPeriodMap]

private lemma rmGaussFactor_zero_aux (e : F) (M : ℕ) (τ : HilbertHalfSpace F) :
    rmGaussFactor e M τ 0 = 1 := by
  simp [rmGaussFactor]

/-- Every level-`r² n` RM theta-null `τ ↦ rmLevelThetaCoord P e n r τ s 0` is holomorphic
on `ℍ^F`. -/
theorem rmLevelThetaCoord_zero_isHolomorphic (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0)
    (s : RMLevelIndex P e (r * r * n)) :
    IsHolomorphic (fun τ : HilbertHalfSpace F ↦ rmLevelThetaCoord P e n r τ s 0) := by
  intro z₀ hz₀
  have han := rmLevelThetaCoord_levelLift_scaled_analyticAt_tau P he hn (r * r * n) 0 s hz₀
  have heq : (fun τ : InfinitePlace F → ℂ ↦
      let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
      (rmGaussFactor e (r * r * n) hτ (rmLevelLift P e (r * r * n) hτ 0))⁻¹ *
        rmLevelThetaCoord P e n r hτ s (rmLevelLift P e (r * r * n) hτ 0)) =
      fun τ : InfinitePlace F → ℂ ↦
        rmLevelThetaCoord P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) s 0 := by
    ext τ
    dsimp only
    rw [rmLevelLift_zero_aux, rmGaussFactor_zero_aux, inv_one, one_mul]
  rw [heq] at han
  exact han.differentiableAt.differentiableWithinAt

/-- Nonvanishing witness on `ℍ^F` for `rmLevelThetaCoord P e n r · s 0 ^ 8` at any `τ`. -/
theorem exists_rmLevelThetaCoord_pow_eight_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (τ : HilbertHalfSpace F) :
    ∃ s : RMLevelIndex P e (r * r * n),
      ((⟨fun τ' ↦ rmLevelThetaCoord P e n r τ' s 0,
        rmLevelThetaCoord_zero_isHolomorphic P he hn.pos.ne' s⟩ :
          HolomorphicHalfSpaceRing F) ^ 8) ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1 0
  refine ⟨s, fun h0 ↦ pow_ne_zero 8 hs ?_⟩
  have h1 := congrFun (congrArg Subtype.val h0) τ
  simpa using h1

omit [NumberField.IsTotallyReal F] in
theorem rmThetaCongSubgroup_map_finiteIndex (P : PolarizationData F) (e : F) (n r : ℕ)
    (c : NarrowClassGroup F) (hM : 8 * (r * r * n) * polDegree (P.t c) e ≠ 0) :
    let Γ₀ := rmThetaCongSubgroup (P.t c) e n r
    let 𝔪 := natIdeal F hM
    let Γ₀' : Subgroup (GL (Fin 2) F) := (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).map
      (GammaPrincipal P 𝔪 c).subtype
    (Γ₀'.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex := by
  intro Γ₀ 𝔪 Γ₀'
  have : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex :=
    finiteIndex_rmThetaCongSubgroup_in_GammaPrincipal P e n r c hM
  have heq : Γ₀'.subgroupOf (GammaPrincipal P 𝔪 c) = Γ₀.subgroupOf (GammaPrincipal P 𝔪 c) := by
    ext g
    simp only [Subgroup.mem_subgroupOf, Γ₀', Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨g', hg', h⟩ ↦ Subtype.ext h ▸ hg', fun hg ↦ ⟨g, hg, rfl⟩⟩
  rwa [heq]

/-- Norm-over-cosets upgrade of any nonzero holomorphic `rmThetaCongSubgroup`-invariant form of
weight `k₀` (bounded at cusps) into a nonzero element of `classicalPrincipalSubmodule`. -/
theorem cosetProd_theta_mem_classicalPrincipalSubmodule (P : PolarizationData F) (k₀ : ℤ)
    (e : F) (n r : ℕ) (c : NarrowClassGroup F)
    (hM : 8 * (r * r * n) * polDegree (P.t c) e ≠ 0)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hφ_ne : φ ≠ 0)
    (hinv : ∀ γ ∈ rmThetaCongSubgroup (P.t c) e n r, slash k₀ γ φ = φ)
    (hbdd : ∀ γ ∈ GL2Plus F, slash k₀ γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    let Γ₀ := rmThetaCongSubgroup (P.t c) e n r
    let 𝔪 := natIdeal F hM
    let Γ₀' : Subgroup (GL (Fin 2) F) := (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).map
      (GammaPrincipal P 𝔪 c).subtype
    letI : (Γ₀'.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex :=
      rmThetaCongSubgroup_map_finiteIndex P e n r c hM
    ∃ Ψ : HolomorphicHalfSpaceRing F,
      Ψ ∈ classicalPrincipalSubmodule P
        (k₀ * Fintype.card (CosetSpace P 𝔪 c Γ₀')) 𝔪 c ∧
      Ψ ≠ 0 := by
  let Γ₀ := rmThetaCongSubgroup (P.t c) e n r
  let 𝔪 := natIdeal F hM
  let Γ₀' : Subgroup (GL (Fin 2) F) := (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).map
    (GammaPrincipal P 𝔪 c).subtype
  have hΓ₀' : Γ₀' ≤ GammaPrincipal P 𝔪 c := by
    rintro γ ⟨g, _, rfl⟩; exact g.2
  have hfi : (Γ₀'.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex :=
    rmThetaCongSubgroup_map_finiteIndex P e n r c hM
  have hinv' : ∀ γ ∈ Γ₀', slash k₀ γ φ = φ := by
    rintro γ ⟨g, hg, rfl⟩; exact hinv g.1 hg
  have hmem := cosetProd_mem_classicalPrincipalForms P k₀ 𝔪 c Γ₀' hΓ₀' hhol hinv' hbdd
  let cs := cosetSlash P k₀ 𝔪 c Γ₀' hΓ₀' hinv'
  let Φ : CosetSpace P 𝔪 c Γ₀' → HolomorphicHalfSpaceRing F := fun q ↦
    ⟨cs q, by
      induction q using QuotientGroup.induction_on with
      | H γ => exact hhol.slash k₀ (inv_mem γ.2.1)⟩
  let Ψ : HolomorphicHalfSpaceRing F := ∏ q : CosetSpace P 𝔪 c Γ₀', Φ q
  have hΨ_val : (Ψ : HilbertHalfSpace F → ℂ) = fun z ↦ ∏ q : CosetSpace P 𝔪 c Γ₀', cs q z := by
    ext z
    change (Finset.univ.prod Φ).1 z = _
    clear hmem
    induction (Finset.univ : Finset (CosetSpace P 𝔪 c Γ₀')) using Finset.induction with
    | empty => simp
    | @insert q s hq _ => simp [Finset.prod_insert hq, Φ]
  have hΦ_ne : ∀ q : CosetSpace P 𝔪 c Γ₀', Φ q ≠ 0 := by
    intro q h0
    induction q using QuotientGroup.induction_on with
    | H γ =>
      have h1 := congrArg Subtype.val h0
      change slash k₀ γ.1⁻¹ φ = 0 at h1
      have h2 := slash_mul k₀ (inv_mem γ.2.1) γ.2.1 φ
      rw [inv_mul_cancel, slash_one] at h2
      have hφ0 : φ = 0 := by rw [h2, h1]; ext z; simp [slash]
      exact hφ_ne hφ0
  have hdom : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hΨ_ne : Ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hΦ_ne q
  refine ⟨Ψ, ?_, hΨ_ne⟩
  change (Ψ : HilbertHalfSpace F → ℂ) ∈ ClassicalPrincipalForms P _ 𝔪 c
  rw [hΨ_val]
  exact hmem

end ThetaGenerators

section SheetedCoverBuilder

/-- Constructs `SheetedCoverData g e` directly from a minimal polynomial `R`, discriminant `Δ`,
splitting roots `α`, dependence polynomial `Q` vanishing on `h`, and local sheet holomorphicity,
via `poly_root_poly_bound` and `poly_root_diff_inv_bound` (`RMComponentGAGAHelpers`). -/
def sheetedCoverData_of_minPoly_and_dep {g e M₀ : ℕ} (hM₀ : 2 * e - 2 ≤ M₀)
    (R : (MvPolynomial (Fin g) ℂ)[X]) (hR : 1 ≤ R.natDegree)
    (Δ : MvPolynomial (Fin g) ℂ) (hΔ : Δ ≠ 0)
    (α h : (Fin g → ℂ) → Fin e → ℂ)
    (hsplit : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 →
      R.map (MvPolynomial.eval x) =
        Polynomial.C (MvPolynomial.eval x R.leadingCoeff) *
          ∏ j : Fin e, (Polynomial.X - Polynomial.C (α x j)))
    (hdistinct : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 → Function.Injective (α x))
    (hdiff_le : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 →
      ‖MvPolynomial.eval x Δ‖ ≤
        ‖MvPolynomial.eval x R.leadingCoeff‖ ^ M₀ *
          ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖α x i - α x j‖)
    (Q : (MvPolynomial (Fin g) ℂ)[X]) (hQ_deg : 1 ≤ Q.natDegree)
    (hQ_eval : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ * Q.leadingCoeff) ≠ 0 →
      ∀ i : Fin e, (Q.map (MvPolynomial.eval x)).eval (h x i) = 0)
    (hlocal : ∀ x₀, MvPolynomial.eval x₀ (R.leadingCoeff * Δ * Q.leadingCoeff) ≠ 0 →
      ∃ U ∈ 𝓝 x₀, ∃ (α' h' : (Fin g → ℂ) → Fin e → ℂ),
        (∀ i, DifferentiableOn ℂ (fun x ↦ α' x i) U ∧ DifferentiableOn ℂ (fun x ↦ h' x i) U) ∧
        ∀ x ∈ U, ∃ σ : Equiv.Perm (Fin e), ∀ i, α' x i = α x (σ i) ∧ h' x i = h x (σ i)) :
    SheetedCoverData g e := by
  let P0 := R.leadingCoeff * Δ
  let Pcov := P0 * Q.leadingCoeff
  have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hR; omega
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  have hP0 : P0 ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hR_ne) hΔ
  have hPcov : Pcov ≠ 0 := mul_ne_zero hP0 (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  let hex₁ := poly_root_diff_inv_bound R Δ hM₀ α hsplit hdiff_le
  let M₁' := hex₁.choose
  let d₁ := hex₁.choose_spec.choose
  let C₁ := hex₁.choose_spec.choose_spec.choose
  have hC₁ : 0 ≤ C₁ := hex₁.choose_spec.choose_spec.choose_spec.1
  have hbd₁ := hex₁.choose_spec.choose_spec.choose_spec.2
  let hex₂ := poly_root_poly_bound R hR
  let M₂' := hex₂.choose
  let d₂ := hex₂.choose_spec.choose
  let C₂ := hex₂.choose_spec.choose_spec.choose
  have hC₂ : 0 ≤ C₂ := hex₂.choose_spec.choose_spec.choose_spec.1
  have hbd₂ := hex₂.choose_spec.choose_spec.choose_spec.2
  let hex₃ := mvPoly_eval_norm_le Q.leadingCoeff
  let C₃ := hex₃.choose
  let d₃ := hex₃.choose_spec.choose
  have hC₃ : 0 ≤ C₃ := hex₃.choose_spec.choose_spec.1
  have hbd₃ := hex₃.choose_spec.choose_spec.2
  let hex₄ := mvPoly_eval_norm_le (Δ * Q.leadingCoeff)
  let C₄ := hex₄.choose
  let d₄ := hex₄.choose_spec.choose
  have hC₄ : 0 ≤ C₄ := hex₄.choose_spec.choose_spec.1
  have hbd₄ := hex₄.choose_spec.choose_spec.2
  exact
    { P := Pcov
      hP := hPcov
      α := α
      h := h
      distinct := fun x hx ↦ hdistinct x (by
        intro h0; apply hx
        simp only [Pcov, P0, map_mul] at h0 ⊢
        rw [show MvPolynomial.eval x R.leadingCoeff * MvPolynomial.eval x Δ = 0 from
          by simpa [P0, map_mul] using h0, zero_mul])
      disc_poly_bound := ⟨M₁', d₁ + M₁' * d₃, C₁ * C₃ ^ M₁', by positivity, fun x hx i j hij ↦ by
        have hx0 : MvPolynomial.eval x P0 ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        have h1 := hbd₁ x hx0 i j hij
        have hq : ‖(MvPolynomial.eval x Q.leadingCoeff) ^ M₁'‖ ≤
            C₃ ^ M₁' * (1 + ∑ k, ‖x k‖) ^ (M₁' * d₃) := by
          rw [norm_pow, mul_comm M₁' d₃, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd₃ x) M₁'
        have hPeq : (MvPolynomial.eval x Pcov) ^ M₁' =
            (MvPolynomial.eval x P0) ^ M₁' * (MvPolynomial.eval x Q.leadingCoeff) ^ M₁' := by
          simp [Pcov, map_mul, mul_pow]
        rw [hPeq, norm_mul, mul_assoc]
        calc ‖(MvPolynomial.eval x P0) ^ M₁'‖ *
              (‖(MvPolynomial.eval x Q.leadingCoeff) ^ M₁'‖ * ‖α x i - α x j‖⁻¹)
            = (‖(MvPolynomial.eval x P0) ^ M₁'‖ * ‖α x i - α x j‖⁻¹) *
                ‖(MvPolynomial.eval x Q.leadingCoeff) ^ M₁'‖ := by ring
          _ ≤ (C₁ * (1 + ∑ k, ‖x k‖) ^ d₁) *
                (C₃ ^ M₁' * (1 + ∑ k, ‖x k‖) ^ (M₁' * d₃)) :=
              mul_le_mul h1 hq (norm_nonneg _) (by positivity)
          _ = (C₁ * C₃ ^ M₁') * (1 + ∑ k, ‖x k‖) ^ (d₁ + M₁' * d₃) := by rw [pow_add]; ring⟩
      α_poly_bound := ⟨M₂', d₂ + M₂' * d₄, C₂ * C₄ ^ M₂', by positivity, fun x hx i ↦ by
        have hrlc : MvPolynomial.eval x R.leadingCoeff ≠ 0 := fun h0 ↦
          hx (by simp [Pcov, P0, map_mul, h0])
        have hx0 : MvPolynomial.eval x P0 ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        have hroot : (R.map (MvPolynomial.eval x)).eval (α x i) = 0 := by
          rw [hsplit x hx0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
        have h2 := hbd₂ x hrlc (α x i) hroot
        have hdq : ‖(MvPolynomial.eval x (Δ * Q.leadingCoeff)) ^ M₂'‖ ≤
            C₄ ^ M₂' * (1 + ∑ k, ‖x k‖) ^ (M₂' * d₄) := by
          rw [norm_pow, mul_comm M₂' d₄, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd₄ x) M₂'
        have hPeq : (MvPolynomial.eval x Pcov) ^ M₂' * α x i =
            (MvPolynomial.eval x (Δ * Q.leadingCoeff)) ^ M₂' *
              ((MvPolynomial.eval x R.leadingCoeff) ^ M₂' * α x i) := by
          simp only [Pcov, P0, map_mul, mul_pow]; ring
        rw [hPeq, norm_mul]
        calc ‖(MvPolynomial.eval x (Δ * Q.leadingCoeff)) ^ M₂'‖ *
              ‖(MvPolynomial.eval x R.leadingCoeff) ^ M₂' * α x i‖
            ≤ (C₄ ^ M₂' * (1 + ∑ k, ‖x k‖) ^ (M₂' * d₄)) *
                (C₂ * (1 + ∑ k, ‖x k‖) ^ d₂) :=
              mul_le_mul hdq h2 (norm_nonneg _) (by positivity)
          _ = (C₂ * C₄ ^ M₂') * (1 + ∑ k, ‖x k‖) ^ (d₂ + M₂' * d₄) := by rw [pow_add]; ring⟩
      Q := Q
      hQ_deg := hQ_deg
      hQ_lc := fun x hx h0 ↦ hx (by simp [Pcov, map_mul, h0])
      hQ_eval := hQ_eval
      local_holomorphic := hlocal }

end SheetedCoverBuilder

end Lib.HilbertModularForms.Geometry.Engine
