module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure

/-!
# Cube Lemma on `U_ab`: Level-Coordinate Bundles Match `Θ₀^* 𝒪(1)` Up to Torsion

Uses `rm_picClass_neg_and_pairing_diag`, `Pic.ParallelogramLaw.pairing_nsmul_left`, and the
`K := Fintype.card (RMLevelIndex P e (r^i · r² n))`-torsion property of `X.σ ω` (Lagrange's
theorem) to prove that in `New.Pic X.U_ab.toScheme`:
- `(2 * K) • ((levelCoordBundle C ω).pull X.U_ab.ι).picClass =
   (2 * K) • ((levelCoordBundle C 0).pull X.U_ab.ι).picClass`,
- `(2 * K) • ((LineBundle.pi (levelCoordBundle C)).pull X.U_ab.ι).picClass =
   (2 * K * K) • ((levelCoordBundle C 0).pull X.U_ab.ι).picClass`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every level section `X.σ ω` is killed by `Fintype.card (RMLevelIndex P e (r^i · r² n))` in
the universal abelian scheme `X.A_U`. -/
theorem rmConcreteFamily_sigma_torsion {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n))) • X.σ ω = 0 := by
  let σHom : RMLevelIndex P e (r ^ i * (r * r * n)) →+ (𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U) :=
    AddMonoidHom.mk' X.σ X.σ_add
  change Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n))) • σHom ω = 0
  rw [← map_nsmul, card_nsmul_eq_zero, map_zero]

/-- Cube lemma in `New.Pic X.U_ab.toScheme`: every level-coordinate line bundle agrees with the
theta-null line bundle `levelCoordBundle C 0` after taking the `(2 * |L|)`-th tensor power. -/
theorem rm_levelCoordBundle_div_pow_trivial {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
        ((levelCoordBundle C ω).pull X.U_ab.ι).picClass =
      (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
        ((levelCoordBundle C 0).pull X.U_ab.ι).picClass := by
  let K := Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  have hσ0 : X.σ 0 = 0 := (AddMonoidHom.mk' X.σ X.σ_add).map_zero
  have hω : ((levelCoordBundle C ω).pull X.U_ab.ι).picClass =
      X.N_U.picClass.atPoint (X.σ ω) := by
    rw [← X.σ_pull ω, Pic.atPoint, Pic.pull_picClass]
  have h0 : ((levelCoordBundle C 0).pull X.U_ab.ι).picClass =
      X.N_U.picClass.atPoint (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U) := by
    rw [← X.σ_pull 0, hσ0, Pic.atPoint, Pic.pull_picClass]
  have h_diag := (rm_picClass_neg_and_pairing_diag P he hn hr hr1 i ιO X (X.σ ω)).2
  have h_pair : K • X.N_U.picClass.pairing (X.σ ω) (X.σ ω) = 0 := by
    rw [← X.parallelogram.pairing_nsmul_left, rmConcreteFamily_sigma_torsion]
    simp [Pic.pairing]
  rw [h_diag, ← mul_nsmul', mul_comm K 2] at h_pair
  rw [hω, h0, ← sub_eq_zero, ← smul_sub]
  exact h_pair

/-- On `X.U_ab`, the Segre product `LineBundle.pi (levelCoordBundle C)` and the theta-null bundle
`levelCoordBundle C 0` have equal positive tensor powers in `New.Pic X.U_ab.toScheme`. -/
theorem rm_pi_levelCoordBundle_pow_eq_thetaNull {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
        ((LineBundle.pi (levelCoordBundle C)).pull X.U_ab.ι).picClass =
      (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n))) *
          Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
        ((levelCoordBundle C 0).pull X.U_ab.ι).picClass := by
  rw [LineBundle.pull_pi, LineBundle.picClass_pi, Finset.smul_sum]
  calc
    ∑ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
        (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
          ((levelCoordBundle C ω).pull X.U_ab.ι).picClass
      = ∑ _ω : RMLevelIndex P e (r ^ i * (r * r * n)),
          (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
            ((levelCoordBundle C 0).pull X.U_ab.ι).picClass :=
        Finset.sum_congr rfl fun ω _ ↦ rm_levelCoordBundle_div_pow_trivial X ω
    _ = (2 * Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n))) *
          Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))) •
            ((levelCoordBundle C 0).pull X.U_ab.ι).picClass := by
        rw [Finset.sum_const, Finset.card_univ, ← mul_nsmul', mul_comm (Fintype.card _)]

end Lib.HilbertModularForms.Geometry.Engine
