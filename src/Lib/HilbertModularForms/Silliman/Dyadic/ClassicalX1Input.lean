module

public import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.TypeStar

/-!
# Classical `X₁(M')_O` and `Ig(2^b)` Input Specification

Defines `ClassicalX1Datum` and `ClassicalX1Input`, capturing the classical `X₁(M')_O`, `Ig(2^b)`,
and `modularRatio` hypotheses (`ConnectedSpecialFiber`, `Ig(2^b)` formal Eisenstein neighborhood,
and `ModularRatioQExpansion` / `ModularRatioCusp`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing PrimeSpectrum TopologicalSpace
open scoped nonZeroDivisors TensorProduct UpperHalfPlane ModularForm

/-- `b`-step Frobenius-twisted Verschiebung composition `h((V_2 ∘ … ∘ V_b)(T))` in char 2. -/
def frobTwistSeries {k : Type*} [Field k]
    (h : PowerSeries (PowerSeries k)) (V : ℕ → PowerSeries (PowerSeries k)) (r : ℕ) :
    PowerSeries (PowerSeries k) :=
  PowerSeries.subst (Nat.rec PowerSeries.X (fun n acc ↦ PowerSeries.subst acc (V (n + 2))) r) h

/-- Minimal classical `X₁(M')_O` + `Ig(2^b)` + `modularRatio` datum for fixed `(O, ϖ, ιK, b, M', ζN)`
(matching `rc-cl`'s `ConnectedSpecialFiber`, `Ig(2^b)` formal Eisenstein neighborhood, and
`ModularRatioQExpansion` / `ModularRatioCusp`). Zero `Track P`, zero `g ≥ 2` Igusa. -/
structure ClassicalX1Datum
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
    [Module.Finite ℤ_[2] O] [IsAdicComplete (maximalIdeal O) O]
    (ϖ : O) (hϖ : Irreducible ϖ) (ιK : FractionRing O →+* ℂ)
    (b M' : ℕ) (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM'odd : Odd M')
    (ζN : O) (hζN : IsPrimitiveRoot ζN (2 ^ b * M')) where
  /-- Smooth projective special fiber `X₁(M')_k` (`k = ResidueField O`). -/
  X₀_k : Scheme.{0}
  [X₀_int : AlgebraicGeometry.IsIntegral X₀_k]
  [X₀_locNoeth : IsLocallyNoetherian X₀_k]
  /-- Supersingular closed point on `X₀_k`. -/
  x_ss : X₀_k
  /-- Affine model `A₀ = Γ(X₁(M')_O \ {j = 0}, 𝒪)`. -/
  A₀ : Type
  [A₀_comm : CommRing A₀]
  [A₀_dom : IsDomain A₀]
  [A₀_noeth : IsNoetherianRing A₀]
  [A₀_ic : IsIntegrallyClosed A₀]
  [A₀_alg : Algebra O A₀]
  [A₀_faith : FaithfulSMul O A₀]
  A₀_k_dom : IsDomain (A₀ ⧸ Ideal.span {algebraMap O A₀ ϖ})
  V₀_k : Spec (.of (A₀ ⧸ Ideal.span {algebraMap O A₀ ϖ})) ⟶ X₀_k
  [V₀_k_open : IsOpenImmersion V₀_k]
  /-- Function field `L = K(X₁(2^b M')_O)`. -/
  L : Type
  [L_field : Field L]
  [L_alg_A₀ : Algebra A₀ L]
  [L_alg_K₀ : Algebra (FractionRing A₀) L]
  [L_tower : IsScalarTower A₀ (FractionRing A₀) L]
  [L_fin : FiniteDimensional (FractionRing A₀) L]
  /-- 1D Igusa curve `π_Ig : Ig ⟶ X₀_k` (`Ig(2^b)`). -/
  Ig : Scheme.{0}
  [Ig_locNoeth : IsLocallyNoetherian Ig]
  [Ig_ne : Nonempty Ig]
  π_Ig : Ig ⟶ X₀_k
  [π_Ig_fin : IsFinite π_Ig]
  hstalks_away : ∀ y : Ig, π_Ig.base y ≠ x_ss → IsDomain (Ig.presheaf.stalk y)
  hdom : ∀ c ∈ irreducibleComponents (Ig : Type _),
    ∃ ηc ∈ c, π_Ig.base ηc = genericPoint X₀_k
  /-- Formal Eisenstein Frobenius-twisted Verschiebung chart around `x_ss`. -/
  B₀ : Type
  B : Type
  [B₀_comm : CommRing B₀]
  [B_comm : CommRing B]
  [B_alg : Algebra B₀ B]
  [B_int : Algebra.IsIntegral B₀ B]
  V_ss : Spec (.of B₀) ⟶ X₀_k
  [V_ss_open : IsOpenImmersion V_ss]
  W_ss : Spec (.of B) ⟶ Ig
  [W_ss_open : IsOpenImmersion W_ss]
  hcomm_ss : Spec.algebraMap B₀ B ≫ V_ss = W_ss ≫ π_Ig
  hpre_ss : π_Ig ⁻¹ᵁ V_ss.opensRange = W_ss.opensRange
  x₀ : Spec (.of B₀)
  hx₀ : V_ss.base x₀ = x_ss
  [x₀_max : x₀.asIdeal.IsMaximal]
  k_ss : Type
  [k_ss_field : Field k_ss]
  [k_ss_char2 : CharP k_ss 2]
  [k_ss_alg : Algebra (Localization.AtPrime x₀.asIdeal) (PowerSeries k_ss)]
  [k_ss_ff : Module.FaithfullyFlat (Localization.AtPrime x₀.asIdeal) (PowerSeries k_ss)]
  h_ss : PowerSeries (PowerSeries k_ss)
  hh0 : PowerSeries.coeff 0 h_ss = PowerSeries.X
  hh1 : IsUnit (PowerSeries.coeff 1 h_ss)
  V_seq : ℕ → PowerSeries (PowerSeries k_ss)
  hV0 : ∀ n, PowerSeries.coeff 0 (V_seq n) = 0
  hV1 : ∀ n, PowerSeries.X ∣ PowerSeries.coeff 1 (V_seq n)
  hV2 : ∀ n, IsUnit (PowerSeries.coeff 2 (V_seq n))
  e_ss : ((Localization.AtPrime x₀.asIdeal ⊗[B₀] B) ⊗[Localization.AtPrime x₀.asIdeal]
      PowerSeries k_ss) ≃+*
    (PowerSeries (PowerSeries k_ss) ⧸ Ideal.span {frobTwistSeries h_ss V_seq (b - 1)})
  /-- Cusp evaluations `qInf, qGam : A →+* O⟦q⟧` (`A = integralClosure A₀ L`) & `μ_{2^b}`-component. -/
  qInf : integralClosure A₀ L →+* PowerSeries O
  qGam : integralClosure A₀ L →+* PowerSeries O
  hqInf_ϖ : qInf (algebraMap A₀ (integralClosure A₀ L) (algebraMap O A₀ ϖ)) = PowerSeries.C ϖ
  hqGam_ϖ : qGam (algebraMap A₀ (integralClosure A₀ L) (algebraMap O A₀ ϖ)) = PowerSeries.C ϖ
  h𝔓Inf_comap : (Ideal.comap qInf (Ideal.span {PowerSeries.C ϖ})).comap
    (algebraMap A₀ (integralClosure A₀ L)) = Ideal.span {algebraMap O A₀ ϖ}
  h𝔓Gam_comap : (Ideal.comap qGam (Ideal.span {PowerSeries.C ϖ})).comap
    (algebraMap A₀ (integralClosure A₀ L)) = Ideal.span {algebraMap O A₀ ϖ}
  U_Ig : Ig.Opens
  [U_Ig_ne : Nonempty U_Ig]
  ι_Ig : (U_Ig : Scheme.{0}) ⟶
    Spec (.of (integralClosure A₀ L ⧸
      Ideal.span {algebraMap A₀ (integralClosure A₀ L) (algebraMap O A₀ ϖ)}))
  hcomm_Ig : ι_Ig ≫ Spec.map (CommRingCat.ofHom
      (Ideal.quotientMap _ (algebraMap A₀ (integralClosure A₀ L)) fun x hx ↦
        let ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx
        Ideal.mem_span_singleton.mpr ⟨algebraMap A₀ _ r, by rw [hr, map_mul]⟩)) ≫ V₀_k =
    U_Ig.ι ≫ π_Ig
  yInf : U_Ig
  yGam : U_Ig
  hyInf_le : Ideal.map (Ideal.Quotient.mk _) (Ideal.comap qInf (Ideal.span {PowerSeries.C ϖ})) ≤
    (ι_Ig.base yInf).asIdeal
  hyGam_le : Ideal.map (Ideal.Quotient.mk _) (Ideal.comap qGam (Ideal.span {PowerSeries.C ϖ})) ≤
    (ι_Ig.base yGam).asIdeal
  hyInf_dom : letI := (ι_Ig.base yInf).isPrime; IsDomain (Localization.AtPrime (ι_Ig.base yInf).asIdeal)
  hyGam_dom : letI := (ι_Ig.base yGam).isPrime; IsDomain (Localization.AtPrime (ι_Ig.base yGam).asIdeal)
  /-- Weight-0 `modularRatio` `f⁴ / E₄^g` bridge at `∞` and `γ·∞`. -/
  modularRatio_bridge : ∀ (g : ℕ), 1 ≤ g →
    ∀ (f : ModularForm (CongruenceSubgroup.Gamma1 (2 ^ b * M')) (g : ℤ)),
      (∃ q_f : PowerSeries O, q_f - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
        UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ) =
          q_f.map (ιK.comp (algebraMap O (FractionRing O)))) →
      Tendsto (fun τ : UpperHalfPlane ↦
          ((f : UpperHalfPlane → ℂ) ∣[(g : ℤ)]
            Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ)
        UpperHalfPlane.atImInfty (nhds 0) →
      ∃ (h : L) (m : ℕ) (b_alg : integralClosure A₀ L) (q_h : PowerSeries O),
        algebraMap (integralClosure A₀ L) L
            (algebraMap A₀ (integralClosure A₀ L) (algebraMap O A₀ ϖ) ^ m) * h =
          algebraMap (integralClosure A₀ L) L b_alg ∧
        qInf b_alg = PowerSeries.C ϖ ^ m * q_h ∧
        q_h - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
        PowerSeries.constantCoeff (qGam b_alg) = 0

attribute [instance] ClassicalX1Datum.X₀_int ClassicalX1Datum.X₀_locNoeth
  ClassicalX1Datum.A₀_comm ClassicalX1Datum.A₀_dom ClassicalX1Datum.A₀_noeth
  ClassicalX1Datum.A₀_ic ClassicalX1Datum.A₀_alg ClassicalX1Datum.A₀_faith
  ClassicalX1Datum.V₀_k_open ClassicalX1Datum.L_field ClassicalX1Datum.L_alg_A₀
  ClassicalX1Datum.L_alg_K₀ ClassicalX1Datum.L_tower ClassicalX1Datum.L_fin
  ClassicalX1Datum.Ig_locNoeth ClassicalX1Datum.Ig_ne ClassicalX1Datum.π_Ig_fin
  ClassicalX1Datum.B₀_comm ClassicalX1Datum.B_comm ClassicalX1Datum.B_alg
  ClassicalX1Datum.B_int ClassicalX1Datum.V_ss_open ClassicalX1Datum.W_ss_open
  ClassicalX1Datum.x₀_max ClassicalX1Datum.k_ss_field ClassicalX1Datum.k_ss_char2
  ClassicalX1Datum.k_ss_alg ClassicalX1Datum.k_ss_ff ClassicalX1Datum.U_Ig_ne

/-- Universal classical `X₁(M')_O` + `Ig(2^b)` + `modularRatio` input contract. -/
def ClassicalX1Input : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
    [Module.Finite ℤ_[2] O] [IsAdicComplete (maximalIdeal O) O]
    (ϖ : O) (hϖ : Irreducible ϖ) (ιK : FractionRing O →+* ℂ)
    (b M' : ℕ) (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM'odd : Odd M')
    (ζN : O) (hζN : IsPrimitiveRoot ζN (2 ^ b * M')),
    Nonempty (ClassicalX1Datum O ϖ hϖ ιK b M' hb hM'5 hM'odd ζN hζN)

end Lib.HilbertModularForms.Silliman.Dyadic
