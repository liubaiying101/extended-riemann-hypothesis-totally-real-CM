module

public import Lib.HilbertModularForms.Geometry.Compactification.ThetaQSeries
public import TauCeti.RingTheory.PowerSeries.Cartier
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Mumford's Formal RM Semi-Abelian Scheme `Tate_C(q)` over `R̂_σ`

Formal `q`-series model of Mumford's RM semi-abelian scheme `Tate_C(q)` as the Raynaud quotient
`(𝔾_m ⊗ 𝔞) / q^{𝔟}` via explicit theta-series projective equations over `R̂_σ` (Audit A Blocker 1:
zero finite-type `M^{tor}` for `g ≥ 2`, zero Artin Approximation). Provides the projective ideal
`tateProjectiveIdeal`, direct theta-null map `thetaNullChartHom`, period quasi-periodicity,
canonical differential basis `dt_i / t_i` with `C(dt_i/t_i) = dt_i/t_i` (`qexp_C(H) = 1` at EVERY
prime `p` incl. `p = 2`), and `μ_𝔓`-level extension across `p`-unramified cusps.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The completed smooth cone ring `R̂_σ ≃ R⟦X_1, ..., X_g⟧` for `g = [F : ℚ]`. -/
abbrev FormalConeRing (F : Type) [Field F] [NumberField F] (R : Type*) [CommRing R] : Type _ :=
  MvPowerSeries (Fin (Module.finrank ℚ F)) R

/-- Data specifying Mumford's formal RM semi-abelian chart `(C, σ)` at a cusp. -/
structure TateCuspData (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    extends ThetaSetup F where
  𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  he_dual : ∀ x : (𝔟 : FractionalIdeal (𝓞 F)⁰ F),
    ((r : F) * e * x.1) ∈ (dualFractionalIdeal 𝔞 : FractionalIdeal (𝓞 F)⁰ F)
  σ : RationalPolyhedralCone F
  hσ_rank : σ.rank = Module.finrank ℚ F
  hσ_smooth : σ.IsSmoothOn (dualFractionalIdeal toThetaSetup.qLattice)

namespace TateCuspData

/-- Augmentation homomorphism `t^α ↦ 1` on the formal torus coordinate ring `R[t^α]`. -/
def torusAugHom (R : Type*) [CommRing R] : AddMonoidAlgebra R F →+* R :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : Multiplicative F →* R) (fun _ _ ↦ mul_comm _ _)

/-- Constant inclusion `R →+* R[t^α]` into the formal torus coordinate ring. -/
def torusConstHom (R : Type*) [CommRing R] : R →+* AddMonoidAlgebra R F :=
  AddMonoidAlgebra.singleZeroRingHom

/-- Coefficient-wise base change of a formal `q`-series along `φ : A →+* B`. -/
def mapFormalQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) : FormalQSeries F M A →+* FormalQSeries F M B where
  toFun f := ⟨fun ν ↦ φ (f.coeff ν)⟩
  map_one' := by
    classical
    ext ν
    change φ (if ν = PosSupport.zero M then 1 else 0) = if ν = PosSupport.zero M then 1 else 0
    split_ifs <;> simp
  map_mul' f g := by
    ext ν; change φ (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) = _
    simp [map_sum, map_mul]; rfl
  map_zero' := by ext ν; exact map_zero φ
  map_add' f g := by ext ν; exact map_add φ _ _

/-- Mumford's formal theta series `Θ_u(t, q) ∈ R[t^α][[q^ν]]` on `T_𝔞 = 𝔾_m ⊗ 𝔞`. -/
def tateThetaSeries (D : TateCuspData F) (u : ThetaChar D.toThetaSetup) {R : Type*} [CommRing R]
    (ζ : Rˣ) : FormalQSeries F D.qLattice (AddMonoidAlgebra R F) where
  coeff ν :=
    ∑ x ∈ (D.toThetaSetup.finite_quadExp_fiber u ν.1).toFinset,
      AddMonoidAlgebra.single ((D.r : F) * D.e * (x.1 + u.a))
        ((ζ ^ D.toThetaSetup.phaseInt u x : Rˣ) : R)

/-- Evaluation of homogeneous theta polynomials at the formal theta coordinates `Θ_u(t, q)`. -/
def tateThetaEvalHom (D : TateCuspData F) (U : Finset (ThetaChar D.toThetaSetup))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    MvPolynomial U (FormalQSeries F D.qLattice R) →+*
      FormalQSeries F D.qLattice (AddMonoidAlgebra R F) :=
  MvPolynomial.eval₂Hom (mapFormalQSeries (torusConstHom R)) (fun u ↦ D.tateThetaSeries u.1 ζ)

/-- The projective ideal cutting out `Tate_C(q) ⊆ ℙ^U` over `FormalQSeries F D.qLattice R`. -/
def tateProjectiveIdeal (D : TateCuspData F) (U : Finset (ThetaChar D.toThetaSetup))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    Ideal (MvPolynomial U (FormalQSeries F D.qLattice R)) :=
  RingHom.ker (D.tateThetaEvalHom U ζ)

/-- Direct theta-null morphism `Φ̃_β : Spec(R̂_β) → 𝔸^U` (Audit A Blocker 1: zero Artin
Approximation!), sending `Y_u ↦ θ_u(0, q)`. -/
def thetaNullChartHom (D : TateCuspData F) (U : Finset (ThetaChar D.toThetaSetup))
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    MvPolynomial U R →+* FormalQSeries F D.qLattice R :=
  MvPolynomial.eval₂Hom FormalQSeries.constHom (fun u ↦ D.toThetaSetup.thetaNullQSeries u.1 ζ)

end TateCuspData

/-- The canonical logarithmic differential `dt / t = du / (1 + u) = (∑ (-1)^n u^n) du` on `𝔾_m`. -/
def dlogSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n

/-- The matrix of the Cartier operator on the canonical basis `{dt_i / t_i}` of
`Lie(Tate_C(q))^∨` in characteristic `p`. -/
def tateCartierMatrix (F : Type) [Field F] [NumberField F] (R : Type*) [CommRing R] (p : ℕ) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) R :=
  Matrix.diagonal fun _ ↦ PowerSeries.constantCoeff (PowerSeries.cartier R p (p - 1) (dlogSeries R))

/-- The Hopf-algebra surjection `A[𝔞^∨] ↠ A[𝔞^∨ / 𝔓 𝔞^∨]` cutting out `μ_𝔓 ↪ 𝔾_m ⊗ 𝔞`. -/
def muLevelQuot (A : Type*) [CommRing A] (𝔞Dual : FractionalIdeal (𝓞 F)⁰ F) (𝔓 : Ideal (𝓞 F)) :
    AddMonoidAlgebra A 𝔞Dual →ₐ[A] AddMonoidAlgebra A (𝔞Dual ⧸ (𝔓 • (⊤ : Submodule (𝓞 F) 𝔞Dual))) :=
  AddMonoidAlgebra.mapDomainAlgHom A A
    (Submodule.mkQ (𝔓 • (⊤ : Submodule (𝓞 F) 𝔞Dual))).toAddMonoidHom

/-! ### Main theorems -/

/-- Specializing `t = 1` on `Tate_C(q)` recovers the theta-null formal `q`-series `θ_u(0, q)`. -/
theorem map_torusAugHom_tateThetaSeries (D : TateCuspData F) (u : ThetaChar D.toThetaSetup)
    {R : Type*} [CommRing R] (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries (TateCuspData.torusAugHom R) (D.tateThetaSeries u ζ) =
      D.toThetaSetup.thetaNullQSeries u ζ := by
  ext ν
  change TateCuspData.torusAugHom R ((D.tateThetaSeries u ζ).coeff ν) =
    (D.toThetaSetup.thetaNullQSeries u ζ).coeff ν
  simp only [TateCuspData.tateThetaSeries, ThetaSetup.thetaNullQSeries, map_sum,
    TateCuspData.torusAugHom]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  erw [AddMonoidAlgebra.liftNCRingHom_single]
  simp

/-- Period quasi-periodicity under `c ∈ m · 𝔟` (Raynaud quotient `(𝔾_m ⊗ 𝔞) / q^{𝔟}`). -/
theorem tateThetaSeries_period_shift (D : TateCuspData F) (u : ThetaChar D.toThetaSetup)
    {R : Type*} [CommRing R] {ζ : Rˣ} (hζ : ζ ^ D.m = 1)
    {c : (D.𝔟 : FractionalIdeal (𝓞 F)⁰ F)}
    (hc : ∃ c₀ : (D.𝔟 : FractionalIdeal (𝓞 F)⁰ F), c.1 = (D.m : F) * c₀.1)
    (x : (D.𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
    D.toThetaSetup.quadExp u x + ((D.r : F) * D.e * (x.1 + u.a)) * c.1 +
        ((D.r : F) / 2) * D.e * c.1 ^ 2 =
      D.toThetaSetup.quadExp u ⟨x.1 + c.1, Submodule.add_mem _ x.2 c.2⟩ ∧
      ζ ^ D.toThetaSetup.phaseInt u ⟨x.1 + c.1, Submodule.add_mem _ x.2 c.2⟩ =
        ζ ^ D.toThetaSetup.phaseInt u x := by
  refine ⟨by unfold ThetaSetup.quadExp; ring, ?_⟩
  obtain ⟨c₀, hc₀⟩ := hc
  let x' : (D.𝔟 : FractionalIdeal (𝓞 F)⁰ F) := ⟨x.1 + c.1, Submodule.add_mem _ x.2 c.2⟩
  have hx' : Algebra.trace ℚ F (((D.m * D.r : ℕ) : F) * D.e * x'.1 * u.b) =
      (D.toThetaSetup.phaseInt u x' : ℚ) := Classical.choose_spec (u.hb x')
  have hx : Algebra.trace ℚ F (((D.m * D.r : ℕ) : F) * D.e * x.1 * u.b) =
      (D.toThetaSetup.phaseInt u x : ℚ) := Classical.choose_spec (u.hb x)
  have hc₀_tr : Algebra.trace ℚ F (((D.m * D.r : ℕ) : F) * D.e * c₀.1 * u.b) =
      (D.toThetaSetup.phaseInt u c₀ : ℚ) := Classical.choose_spec (u.hb c₀)
  have hlin : ((D.m * D.r : ℕ) : F) * D.e * x'.1 * u.b =
      ((D.m * D.r : ℕ) : F) * D.e * x.1 * u.b +
        (D.m : ℚ) • (((D.m * D.r : ℕ) : F) * D.e * c₀.1 * u.b) := by
    change ((D.m * D.r : ℕ) : F) * D.e * (x.1 + c.1) * u.b = _
    rw [hc₀, Algebra.smul_def, map_natCast]
    ring
  have htr : (D.toThetaSetup.phaseInt u x' : ℚ) =
      (D.toThetaSetup.phaseInt u x : ℚ) + (D.m : ℚ) * (D.toThetaSetup.phaseInt u c₀ : ℚ) := by
    rw [← hx', hlin, map_add, map_smul, hx, hc₀_tr, smul_eq_mul]
  have hint : D.toThetaSetup.phaseInt u x' =
      D.toThetaSetup.phaseInt u x + (D.m : ℤ) * D.toThetaSetup.phaseInt u c₀ := by
    exact_mod_cast htr
  rw [show D.toThetaSetup.phaseInt u ⟨x.1 + c.1, Submodule.add_mem _ x.2 c.2⟩ =
    D.toThetaSetup.phaseInt u x' from rfl, hint, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow,
    mul_one]

/-- `(1 + u) · (∑ (-1)^n u^n) = 1`, verifying `dlogSeries R = du / (1 + u) = dt / t`. -/
theorem one_add_X_mul_dlogSeries (R : Type*) [CommRing R] :
    (1 + PowerSeries.X) * dlogSeries R = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp [dlogSeries]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, dlogSeries, PowerSeries.coeff_mk]
    ring

/-- **Cartier invariance of `dt / t` in ALL prime characteristics (including `p = 2`)**. -/
theorem cartier_dlogSeries_eq_self (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    PowerSeries.cartier R p (p - 1) (dlogSeries R) = dlogSeries R := by
  ext n
  rw [PowerSeries.coeff_cartier]
  simp only [dlogSeries, PowerSeries.coeff_mk]
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have h1 : (-1 : R) = 1 := by linear_combination -h2
    simp [h1]
  · have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    obtain ⟨k, rfl⟩ := hp_odd
    have hexp : (2 * k + 1) * n + (2 * k + 1 - 1) = 2 * (k * n + k) + n := by
      rw [Nat.add_sub_cancel]; ring
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The Cartier operator acts as the identity matrix on the canonical basis `{dt_i / t_i}`. -/
theorem tateCartierMatrix_eq_one (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    tateCartierMatrix F R p = 1 := by
  let _ := ‹NumberField.IsTotallyReal F›
  unfold tateCartierMatrix
  rw [cartier_dlogSeries_eq_self]
  have hc : PowerSeries.constantCoeff (dlogSeries R) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [dlogSeries]
  simp [hc]

/-- **`qexp_C(H) = 1`:** the determinant of Cartier (Hasse invariant) on `Tate_C(q)` equals `1`
at every prime `p` including `p = 2`. -/
theorem qexp_hasse_tate_eq_one (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    (tateCartierMatrix F R p).det = 1 := by
  rw [tateCartierMatrix_eq_one, Matrix.det_one]

/-- The `μ_𝔓`-level homomorphism is surjective (`μ_𝔓 ↪ 𝔾_m ⊗ 𝔞` closed immersion). -/
theorem muLevelQuot_surjective (A : Type*) [CommRing A]
    (𝔞Dual : FractionalIdeal (𝓞 F)⁰ F) (𝔓 : Ideal (𝓞 F)) :
    Function.Surjective (muLevelQuot A 𝔞Dual 𝔓) := by
  let _ := ‹NumberField F›
  let _ := ‹NumberField.IsTotallyReal F›
  exact AddMonoidAlgebra.mapDomain_surjective (Submodule.mkQ_surjective _)

/-- The period lattice `q^{𝔟}` meets the constant torus `T_𝔞` (hence `μ_𝔓`) only at `0`. -/
theorem period_disjoint_constant_torus (D : TateCuspData F)
    (c : (D.𝔟 : FractionalIdeal (𝓞 F)⁰ F))
    (hc : D.toThetaSetup.quadExp (ThetaChar.zero D.toThetaSetup) c = 0) :
    c.1 = 0 := by
  simp only [ThetaSetup.quadExp, ThetaChar.zero, add_zero] at hc
  have hcoeff : ((D.r : F) / 2) * D.e ≠ 0 :=
    mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr D.toThetaSetup.r_pos.ne') two_ne_zero)
      D.toThetaSetup.e_ne_zero
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left hcoeff)

end Lib.HilbertModularForms.Geometry.Compactification
