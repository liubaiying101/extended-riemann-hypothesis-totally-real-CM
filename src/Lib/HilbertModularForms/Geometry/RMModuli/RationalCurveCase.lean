module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.FormalPoint
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Full
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
public import TauCeti.RingTheory.PowerSeries.EulerDiffDerivation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison

/-!
# The `g = 1` (`F = ℚ`) Rational Curve Branch

For `g = [F : ℚ] = 1` (`F = ℚ`), Hilbert–Blumenthal varieties reduce to classical modular curves
where the boundary has codimension `1`. Rather than using higher-dimensional toroidal fans or RM
degeneration, this file bridges directly to Tau Ceti's modular curves and Tate curve:
- `TauCeti.AlgebraicGeometry.ModuliProblem.gamma` (`[Γ(m)]` full level structure, rigid and
  finite étale over `Ell/B` when `m ≥ 3` is invertible on `B`);
- `TauCeti.tateCurve` over `ℤ⟦q⟧` (valid in all characteristics, including `2` and `3`), its
  canonical differential `du/u` (`eulerDiffDerivation_tateFormalX`, `eulerDiffDerivation_tateFormalY`),
  and its integral `q`-expansion comparison `TauCeti.integralModularFormEquivIntegralAtCusps`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField PowerSeries
open Lib.HilbertModularForms TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.RMModuli

/-! ### `F = ℚ` specialization of Hilbert half-space and odd polarizations -/

/-- For `F = ℚ`, the Hilbert upper half-space `ℍ^ℚ = InfinitePlace ℚ → ℍ` is canonically
equivalent to the classical upper half-plane `ℍ`. -/
def ratHalfSpaceEquiv : HilbertHalfSpace ℚ ≃ UpperHalfPlane where
  toFun τ := τ Rat.infinitePlace
  invFun z _ := z
  left_inv τ := by
    funext w
    rw [Subsingleton.elim w Rat.infinitePlace]
  right_inv _ := rfl

/-- The ring isomorphism `𝓞 ℚ ≃+* ℤ` from Mathlib. -/
abbrev ratRingOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ :=
  Rat.ringOfIntegersEquiv

/-- Degree check: `[ℚ : ℚ] = 1`. -/
theorem rat_finrank_eq_one : Module.finrank ℚ ℚ = 1 := by
  exact Module.finrank_self ℚ

/-- `ℚ` is totally real. -/
theorem rat_isTotallyReal : NumberField.IsTotallyReal ℚ := by
  infer_instance

/-- Helper: for `F = ℚ`, `polIndexIdeal 1 1 = ⊤`. -/
private lemma polIndexIdeal_one_one :
    polIndexIdeal (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) 1 = ⊤ := by
  ext x
  simp [polIndexIdeal]

/-- For `F = ℚ` and the trivial polarization `𝒫 = 1`, `e = 1` is an odd prime-to-`2p` polarization
choice of degree `d = 1` for every prime `p` (including `p = 2`). -/
theorem rat_isOddPolChoice_one (p : ℕ) (hp : p.Prime) :
    IsOddPolChoice (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) p 1 := by
  let _ := hp
  refine ⟨?_, NumberField.isTotallyPositive_one, ?_⟩
  · simp
  · rw [polDegree, polIndexIdeal_one_one, Ideal.absNorm_top]
    exact Nat.coprime_one_left _

/-- For `F = ℚ`, `polDegree 1 1 = 1`. -/
theorem rat_polDegree_one : polDegree (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) 1 = 1 := by
  rw [polDegree, polIndexIdeal_one_one, Ideal.absNorm_top]

/-! ### Modular curve `[Γ(m)]` bridge (`TauCeti.AlgebraicGeometry.ModularCurve`) -/

/-- For any admissible auxiliary level `m` of `ℚ` (`IsAdmissibleAuxLevel ℚ p 1 𝔫 m`) and any base
scheme `B` on which `m` is invertible, Tau Ceti's full level-`m` moduli problem `[Γ(m)]` is rigid
and isomorphic to `[Γ(m)]_naive`. -/
theorem rat_gamma_rigid_and_iso_naive {p m : ℕ} {𝔫 : Ideal (𝓞 ℚ)}
    (hm : IsAdmissibleAuxLevel ℚ p 1 𝔫 m) [NeZero m]
    (B : Scheme.{0}) (hmB : ∀ b : B, (m : B.residueField b) ≠ 0) :
    (ModuliProblem.gamma B m).IsRigid ∧
      Nonempty (ModuliProblem.gamma B m ≅ ModuliProblem.gammaNaive B m) :=
  ⟨ModuliProblem.isRigid_gamma B m hmB hm.1, ⟨ModuliProblem.gammaIsoGammaNaive B m hmB⟩⟩

/-- For `m` invertible on `B`, `[Γ(m)]` is finite and étale over `Ell/B` (combining
`hasProperty_isFinite_gammaRelRepData` and `hasProperty_etale_gammaRelRepData`). -/
theorem rat_gamma_finite_and_etale {p m : ℕ} {𝔫 : Ideal (𝓞 ℚ)}
    (hm : IsAdmissibleAuxLevel ℚ p 1 𝔫 m) [NeZero m]
    (B : Scheme.{0}) (hmB : ∀ b : B, (m : B.residueField b) ≠ 0) :
    (ModuliProblem.gammaRelRepData B m).HasProperty @IsFinite ∧
      (ModuliProblem.gammaRelRepData B m).HasProperty @Etale := by
  let _ := hm
  exact ⟨ModuliProblem.hasProperty_isFinite_gammaRelRepData B m,
    ModuliProblem.hasProperty_etale_gammaRelRepData B m hmB⟩

/-! ### Tate curve and `q`-expansion bridge (`TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve`) -/

/-- The canonical Tate curve over `ℤ⟦q⟧` satisfies the canonical-differential identities
`(u ∂/∂u - v ∂/∂v) X = 2Y + X` and `(u ∂/∂u - v ∂/∂v) Y = 3X² + a₄(q) - Y` over ANY commutative
ring `R` (including characteristic `2` and `3`). -/
theorem rat_tateCurve_canonical_differential (R : Type*) [CommRing R] :
    PowerSeries.eulerDiffDerivation R (TauCeti.tateFormalX R) =
        2 * TauCeti.tateFormalY R + TauCeti.tateFormalX R ∧
      PowerSeries.eulerDiffDerivation R (TauCeti.tateFormalY R) =
        3 * TauCeti.tateFormalX R ^ 2 +
          TauCeti.tateParamHom R TauCeti.tateCurve.a₄ - TauCeti.tateFormalY R :=
  ⟨TauCeti.eulerDiffDerivation_tateFormalX, TauCeti.eulerDiffDerivation_tateFormalY⟩

/-- The Tate curve discriminant `Δ(q) = q · u(q)` has `u(0) = 1` in `ℤ⟦q⟧`, making `tateCurve`
elliptic over `ℤ⸨q⸩` and nodal at `q = 0`. -/
theorem rat_tateCurve_discriminant_unit :
    ∃ u : ℤ⟦X⟧, TauCeti.tateCurve.Δ = PowerSeries.X * u ∧ PowerSeries.constantCoeff u = 1 := by
  obtain ⟨u, hu₀, -, hΔ⟩ := TauCeti.exists_tateCurve_Δ_eq_X_mul
  exact ⟨u, hΔ, hu₀⟩

/-- Level-one `g = 1` integral `q`-expansion bridge: for every weight `k : ℤ`, Tate specialization
identifies Tau Ceti's integral modular forms `integralModularFormSubmodule k` with analytic modular
forms having integer `q`-expansion coefficients (via `integralModularFormEquivIntegralAtCusps`). -/
theorem rat_integral_qexp_bridge (k : ℕ) :
    Nonempty (TauCeti.WeierstrassCurve.integralModularFormSubmodule k ≃ₗ[ℤ]
      TauCeti.ModularForm.integralAtCusps (Int.castRingHom ℂ).range
        (CongruenceSubgroup.Gamma 1) (k : ℤ)) := by
  have hΓ : (CongruenceSubgroup.Gamma 1 : Subgroup (GL (Fin 2) ℝ)) =
      (Matrix.SpecialLinearGroup.mapGL ℝ :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℝ).range := by
    rw [CongruenceSubgroup.Gamma_one_top, Subgroup.map_top]
  refine ⟨(TauCeti.integralModularFormEquivIntegralAtCusps k).trans
    { toFun := fun f => ⟨ModularForm.restrict hΓ.le f.1,
        (TauCeti.ModularForm.restrict_mem_integralAtCusps_iff hΓ.le).mpr f.2⟩
      invFun := fun f => ⟨ModularForm.restrict hΓ.ge f.1,
        (TauCeti.ModularForm.restrict_mem_integralAtCusps_iff hΓ.ge).mpr f.2⟩
      left_inv := fun f => by ext z; rfl
      right_inv := fun f => by ext z; rfl
      map_add' := fun f g => by ext z; rfl
      map_smul' := fun c f => by ext z; rfl }⟩

end Lib.HilbertModularForms.Geometry.RMModuli
