module

public import Lib.HilbertModularForms.Geometry.Engine.FormalQExpDKBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaLattice
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.RegularLocalRing.RegularAlgebraMap.Basic

/-!
# `(2πi)^{kg}` Tate vs Hodge Frame `q`-Expansion Normalization (`QExpNorm`)

1. Complex differential normalization `dlog(exp(2πi z)) = 2πi dz`: proves
   `tateLogDeriv_exp_twoPiI`, `det_tateLogDerivLinear_zpow`, and `prod_tateLogDeriv_zpow`,
   establishing `(2πi)^{kg} = twoPiIPow F k` as the transition factor between the algebraic
   Tate logarithmic-differential frame `dlog t₁ ∧ ... ∧ dlog t_g` and the complex Hodge frame
   `dz₁ ∧ ... ∧ dz_g` on `RMComplexSpace F`.
2. Algebraic `q`-expansion `qOOfFormalTuple` via `formalTupleToQExp`, preserving injectivity on
   `U⁺`-invariant formal series (`FormalRingQ0`) and `Gal(K/ℚ)` equivariance `hgal_qO`.
3. `anCompTateNorm`: divides `anHodge` by `twoPiIPow F k` (`twoPiIPow F (-k) • anHodge`),
   preserving holomorphicity, `Gamma P 𝔫 c`-equivariance, and injectivity, and discharging
   `S3CyclotomicRatModelData.hqExp_comp` from the `(2πi)^{kg}` Hodge-vs-Tate identity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits NumberField
  NumberField.InfinitePlace TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section TateDifferentialNorm

lemma twoPiI_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Hodge-to-Tate frame transition factor `(2πi)^{kg}` for `[F : ℚ] = g` and weight `k : ℤ`. -/
def twoPiIPow (F : Type) [Field F] [NumberField F] (k : ℤ) : ℂ :=
  ((2 * Real.pi * Complex.I : ℂ) ^ Fintype.card (InfinitePlace F)) ^ k

lemma twoPiIPow_ne_zero (F : Type) [Field F] [NumberField F] (k : ℤ) :
    twoPiIPow F k ≠ 0 :=
  zpow_ne_zero k (pow_ne_zero _ twoPiI_ne_zero)

lemma twoPiIPow_neg (F : Type) [Field F] [NumberField F] (k : ℤ) :
    twoPiIPow F (-k) = (twoPiIPow F k)⁻¹ := by
  simp [twoPiIPow, zpow_neg]

lemma twoPiIPow_add (F : Type) [Field F] [NumberField F] (k₁ k₂ : ℤ) :
    twoPiIPow F (k₁ + k₂) = twoPiIPow F k₁ * twoPiIPow F k₂ := by
  simp [twoPiIPow, zpow_add₀ (pow_ne_zero _ twoPiI_ne_zero)]

@[simp]
lemma twoPiIPow_inv_mul (F : Type) [Field F] [NumberField F] (k : ℤ) :
    twoPiIPow F (-k) * twoPiIPow F k = 1 := by
  rw [twoPiIPow_neg, inv_mul_cancel₀ (twoPiIPow_ne_zero F k)]

@[simp]
lemma twoPiIPow_mul_inv (F : Type) [Field F] [NumberField F] (k : ℤ) :
    twoPiIPow F k * twoPiIPow F (-k) = 1 := by
  rw [mul_comm, twoPiIPow_inv_mul]

/-- `d(exp(2πi z))/dz = 2πi · exp(2πi z)` on `ℂ`. -/
lemma deriv_exp_twoPiI (z : ℂ) :
    deriv (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w)) z =
      2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w) (2 * Real.pi * Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I : ℂ)
  rw [(hlin.cexp).deriv, mul_comm]

/-- Logarithmic derivative of `t = exp(2πi z)`: `dt / t = 2πi · dz`. -/
lemma tateLogDeriv_exp_twoPiI (z : ℂ) :
    deriv (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * w)) z /
      Complex.exp (2 * Real.pi * Complex.I * z) = 2 * Real.pi * Complex.I := by
  rw [deriv_exp_twoPiI, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- Diagonal Jacobian `2πi · id` on `RMComplexSpace F` identifying `dlog t_w = 2πi dz_w`. -/
def tateLogDerivLinear (F : Type) [Field F] [NumberField F] :
    RMComplexSpace F →ₗ[ℂ] RMComplexSpace F :=
  (2 * Real.pi * Complex.I : ℂ) • LinearMap.id

/-- Determinant of the Tate-vs-Hodge tangent Jacobian on `RMComplexSpace F` equals `(2πi)^g`. -/
lemma det_tateLogDerivLinear (F : Type) [Field F] [NumberField F] :
    LinearMap.det (tateLogDerivLinear F) =
      (2 * Real.pi * Complex.I : ℂ) ^ Fintype.card (InfinitePlace F) := by
  dsimp only [tateLogDerivLinear]
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_eq_card_basis (Pi.basisFun ℂ (InfinitePlace F))]

/-- `k`-th tensor power determinant of `tateLogDerivLinear F` is `twoPiIPow F k = (2πi)^{kg}`. -/
lemma det_tateLogDerivLinear_zpow (F : Type) [Field F] [NumberField F] (k : ℤ) :
    (LinearMap.det (tateLogDerivLinear F)) ^ k = twoPiIPow F k := by
  rw [det_tateLogDerivLinear]; rfl

/-- Product of logarithmic derivatives `(∏_w dlog(exp(2πi z_w)))^k = (2πi)^{kg}`. -/
lemma prod_tateLogDeriv_zpow (F : Type) [Field F] [NumberField F] (k : ℤ) (τ : RMComplexSpace F) :
    (∏ w : InfinitePlace F,
      deriv (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * z)) (τ w) /
        Complex.exp (2 * Real.pi * Complex.I * τ w)) ^ k = twoPiIPow F k := by
  simp_rw [tateLogDeriv_exp_twoPiI, Finset.prod_const, Finset.card_univ]; rfl

end TateDifferentialNorm

section FormalTupleQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Algebraic `q`-expansion `qO : Γ(ℒ_O, ⊤) →ₗ[O_N] QExpansion F O_N` obtained from a
component-tuple Tate `q`-series map via Dasgupta–Kakde's `formalTupleToQExp`. -/
def qOOfFormalTuple (P : PolarizationData F) {m N : ℕ} [NeZero m]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    (qFormal :
      let O_N := CycAway m N
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Γ(ℒ_O.obj, ⊤) →ₗ[O_N] (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) O_N)) :
    let O_N := CycAway m N
    letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
    letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    Γ(ℒ_O.obj, ⊤) →ₗ[O_N] QExpansion F O_N :=
  (formalTupleToQExp P (CycAway m N)).comp qFormal

lemma qOOfFormalTuple_injective (P : PolarizationData F) {m N : ℕ} [NeZero m]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    (qFormal :
      let O_N := CycAway m N
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Γ(ℒ_O.obj, ⊤) →ₗ[O_N] (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) O_N))
    (hinj : Function.Injective qFormal)
    (hinv : ∀ l c, qFormal l c ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits
      le_rfl (CycAway m N)) :
    Function.Injective (qOOfFormalTuple P toBase ℒ_O qFormal) := by
  let _ : Y_O.Over (Spec (.of (CycAway m N))) := ⟨toBase⟩
  let _ : Module (CycAway m N) Γ(ℒ_O.obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (CycAway m N) ℒ_O.obj ⊤
  rw [injective_iff_map_eq_zero]
  intro l hl
  exact hinj <| (formalTupleToQExp_injective_of_unitInvariant P (CycAway m N) (hinv l) hl).trans
    (map_zero qFormal).symm

lemma qOOfFormalTuple_galois (P : PolarizationData F) {m N : ℕ} [NeZero m]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    (qFormal :
      let O_N := CycAway m N
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Γ(ℒ_O.obj, ⊤) →ₗ[O_N] (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) O_N))
    (galL : Gal(CyclotomicField m ℚ/ℚ) → Γ(ℒ_O.obj, ⊤) →+ Γ(ℒ_O.obj, ⊤))
    (hgal_formal : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (l : Γ(ℒ_O.obj, ⊤)) c,
      qFormal (galL σ l) c =
        TateCuspData.mapFormalQSeries (galAwayEquiv N σ).toRingHom (qFormal l c)) :
    ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (l : Γ(ℒ_O.obj, ⊤)),
      qOOfFormalTuple P toBase ℒ_O qFormal (galL σ l) =
        QExpansion.map (galAwayEquiv N σ).toRingHom (qOOfFormalTuple P toBase ℒ_O qFormal l) := by
  intro σ l
  change formalTupleToQExp P (CycAway m N) (qFormal (galL σ l)) =
    QExpansion.map (galAwayEquiv N σ).toRingHom (formalTupleToQExp P (CycAway m N) (qFormal l))
  rw [← formalTupleToQExp_map P (galAwayEquiv N σ).toRingHom (qFormal l)]
  exact congrArg (formalTupleToQExp P (CycAway m N)) (funext fun c ↦ hgal_formal σ l c)

end FormalTupleQExp

section TateNormalizedAnComp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `ofComponents P k 𝔫` commutes with scalar multiplication by `a : ℂ` on `Gamma P 𝔫 c`-invariant
tuples. -/
lemma ofComponents_smul_eq (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (a : ℂ) {φ : NarrowClassGroup F → HilbertHalfSpace F → ℂ} :
    ofComponents P k 𝔫 (a • φ) = a • ofComponents P k 𝔫 φ := by
  ext z g
  change slash k (componentDecomp P 𝔫 g).2.1⁻¹ (a • φ (componentDecomp P 𝔫 g).1) z =
    a * slash k (componentDecomp P 𝔫 g).2.1⁻¹ (φ (componentDecomp P 𝔫 g).1) z
  simp [slash]; ring

/-- `qExp P k (ofComponents P k 𝔫 (a • φ)) = a • qExp P k (ofComponents P k 𝔫 φ)` for holomorphic
component tuples. -/
lemma qExp_ofComponents_smul (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (a : ℂ) {φ : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hholo : ∀ c, IsHolomorphic (φ c)) :
    qExp P k (ofComponents P k 𝔫 (a • φ)) = a • qExp P k (ofComponents P k 𝔫 φ) := by
  have hmem : ofComponents P k 𝔫 φ ∈ holomorphicSubmodule (F := F) := fun g ↦
    (hholo (componentDecomp P 𝔫 g).1).slash k (inv_mem (componentDecomp_spec P 𝔫 g).1)
  rw [ofComponents_smul_eq P a]
  exact (qExpLinear P k).map_smul a ⟨ofComponents P k 𝔫 φ, hmem⟩

/-- Rescales a complex Hodge-frame evaluation `anHodge` by `(2πi)^{-kg} = twoPiIPow F (-k)` so
that its analytic `q`-expansion agrees with the `dlog t`-normalized algebraic Tate `q`-expansion
`qO` without transcendental factors. -/
def anCompTateNorm {F : Type} [Field F] [NumberField F] {m N : ℕ} [NeZero m]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    [Algebra (CyclotomicField m ℚ) ℂ] (k : ℤ)
    (anHodge :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ)) :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
      (NarrowClassGroup F → HilbertHalfSpace F → ℂ) :=
  twoPiIPow F (-k) • anHodge

omit [NumberField.IsTotallyReal F] in
lemma anCompTateNorm_holo {m N : ℕ} [NeZero m] {Y_O : Scheme.{0}}
    (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    [Algebra (CyclotomicField m ℚ) ℂ] (k : ℤ)
    (anHodge :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (hholo : ∀ s c, IsHolomorphic (anHodge s c)) (s) (c) :
    IsHolomorphic (anCompTateNorm toBase ℒ_O k anHodge s c) :=
  (hholo s c).const_smul (twoPiIPow F (-k))

lemma anCompTateNorm_gamma {m N : ℕ} [NeZero m] {Y_O : Scheme.{0}}
    (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    [Algebra (CyclotomicField m ℚ) ℂ] (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (anHodge :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (hgamma : ∀ s c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (anHodge s c) = anHodge s c)
    (s) (c) (γ : GL (Fin 2) F) (hγ : γ ∈ Gamma P 𝔫 c) :
    slash k γ (anCompTateNorm toBase ℒ_O k anHodge s c) =
      anCompTateNorm toBase ℒ_O k anHodge s c := by
  change slash k γ (twoPiIPow F (-k) • anHodge s c) = twoPiIPow F (-k) • anHodge s c
  rw [← slashLinear_apply, (slashLinear k γ).map_smul, slashLinear_apply, hgamma s c γ hγ]

omit [NumberField.IsTotallyReal F] in
lemma anCompTateNorm_injective {m N : ℕ} [NeZero m] {Y_O : Scheme.{0}}
    (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    [Algebra (CyclotomicField m ℚ) ℂ] (k : ℤ)
    (anHodge :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (hinj : Function.Injective anHodge) :
    Function.Injective (anCompTateNorm toBase ℒ_O k anHodge) := by
  intro x y hxy
  apply hinj
  exact smul_right_injective _ (twoPiIPow_ne_zero F (-k)) hxy

/-- **Discharges `S3CyclotomicRatModelData.hqExp_comp`** from the `(2πi)^{kg}` Tate-vs-Hodge
frame comparison `qExp(anHodge(1 ⊗ l)) = (2πi)^{kg} · qO(l)`. -/
theorem hqExp_comp_of_twoPiI_tateNorm (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {m N : ℕ} (hN : N ≠ 0) [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ]
    {Y_O : Scheme.{0}} (toBase : Y_O ⟶ Spec (.of (CycAway m N))) (ℒ_O : InvertibleSheaf Y_O)
    (qO :
      let O_N := CycAway m N
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Γ(ℒ_O.obj, ⊤) →ₗ[O_N] QExpansion F O_N)
    (anHodge :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ]
        (NarrowClassGroup F → HilbertHalfSpace F → ℂ))
    (hholo : ∀ s c, IsHolomorphic (anHodge s c))
    (htate_norm : ∀ l : Γ(ℒ_O.obj, ⊤),
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      qExp P k (ofComponents P k 𝔫 (anHodge ((1 : ℂ) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l)))) =
        twoPiIPow F k • QExpansion.map ((algebraMap K ℂ).comp (awayLift (m := m) N hN)) (qO l)) :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (c : ℂ) (l : Γ(ℒ_O.obj, ⊤)),
      qExp P k (ofComponents P k 𝔫
          (anCompTateNorm toBase ℒ_O k anHodge (c ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l)))) =
        c • QExpansion.map ((algebraMap K ℂ).comp (awayLift (m := m) N hN)) (qO l) := by
  intro K c l
  let _ := awayIntegersModule N toBase ℒ_O
  have hc_eq : c ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l) = c • ((1 : ℂ) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have han : anCompTateNorm toBase ℒ_O k anHodge (c ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l)) =
      (c * twoPiIPow F (-k)) • anHodge ((1 : ℂ) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l)) := by
    rw [hc_eq, map_smul]
    change c • (twoPiIPow F (-k) • anHodge _) = _
    rw [smul_smul]
  rw [han, qExp_ofComponents_smul P (c * twoPiIPow F (-k)) (hholo _), htate_norm l,
    smul_smul, mul_assoc, twoPiIPow_inv_mul F k, mul_one]

end TateNormalizedAnComp

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
