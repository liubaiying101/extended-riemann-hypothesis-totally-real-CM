module

public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteGaloisModel
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Concrete `RMConcreteCyclotomicModelInput` Instantiation on `Y_O / Spec ℤ[1/N, ζ_m]`

Wires the integral cyclotomic minimal compactification `(Y_O ⟶ Spec (Localization.Away (N : 𝓞 K)),
ℒ_O)` over `K = CyclotomicField m ℚ` (`L = Γ(ℒ_O.obj, ⊤)`) with localization embedding `awayLift`,
bounded `q`-expansions over `ℤ[1/N, ζ_m]`, cusp boundary `cM`, `an`, `diaK`, and `galL` into
`RMConcreteCyclotomicModelInput P k 𝔫 m`, yielding `HMFClause1Prop F ∧ HMFDiamondRatProp F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module NumberField TauCeti.AlgebraicGeometry
open TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

section AwayCyclotomic

variable {m : ℕ} [NeZero m]

/-- Shorthand for `ℤ[1/N, ζ_m] = Localization.Away (N : 𝓞 (CyclotomicField m ℚ))`. -/
abbrev CycAway (m N : ℕ) : Type := Localization.Away (N : 𝓞 (CyclotomicField m ℚ))

/-- Ring embedding `Localization.Away (N : 𝓞 K) →+* K` for `K = CyclotomicField m ℚ`, `N ≠ 0`. -/
def awayLift (N : ℕ) (hN : N ≠ 0) : CycAway m N →+* CyclotomicField m ℚ :=
  IsLocalization.Away.lift (N : 𝓞 (CyclotomicField m ℚ))
    (show IsUnit (algebraMap (𝓞 (CyclotomicField m ℚ)) (CyclotomicField m ℚ)
      (N : 𝓞 (CyclotomicField m ℚ))) by
      rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN))

omit [NeZero m] in
@[simp]
lemma awayLift_algebraMap (N : ℕ) (hN : N ≠ 0) (a : 𝓞 (CyclotomicField m ℚ)) :
    awayLift (m := m) N hN (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a) =
      (a : CyclotomicField m ℚ) :=
  IsLocalization.lift_eq _ a

omit [NeZero m] in
lemma awayLift_injective (N : ℕ) (hN : N ≠ 0) :
    Function.Injective (awayLift (m := m) N hN) := by
  intro x y hxy
  obtain ⟨r, a, hx⟩ := IsLocalization.Away.surj (N : 𝓞 (CyclotomicField m ℚ)) x
  obtain ⟨s, b, hy⟩ := IsLocalization.Away.surj (N : 𝓞 (CyclotomicField m ℚ)) y
  have hxK := congrArg (awayLift (m := m) N hN) hx
  have hyK := congrArg (awayLift (m := m) N hN) hy
  simp only [map_mul, map_pow, awayLift_algebraMap] at hxK hyK
  have heqK : (a : CyclotomicField m ℚ) *
        ((N : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ) ^ s =
      (b : CyclotomicField m ℚ) *
        ((N : 𝓞 (CyclotomicField m ℚ)) : CyclotomicField m ℚ) ^ r := by
    rw [← hxK, hxy, mul_right_comm, hyK]
  have heqO : a * (N : 𝓞 (CyclotomicField m ℚ)) ^ s = b * (N : 𝓞 (CyclotomicField m ℚ)) ^ r :=
    Subtype.ext heqK
  let αN := algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (N : 𝓞 (CyclotomicField m ℚ))
  have hx_mul : x * αN ^ (r + s) =
      algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (a * (N : 𝓞 _) ^ s) := by
    rw [pow_add, ← mul_assoc, hx, map_mul, map_pow]
  have hy_mul : y * αN ^ (r + s) =
      algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (b * (N : 𝓞 _) ^ r) := by
    rw [pow_add, mul_comm (αN ^ r), ← mul_assoc, hy, map_mul, map_pow]
  rw [heqO, ← hy_mul] at hx_mul
  exact ((IsLocalization.Away.algebraMap_isUnit
    (S := CycAway m N) (N : 𝓞 (CyclotomicField m ℚ))).pow (r + s)).mul_right_cancel hx_mul

def awayLiftRingEquiv {m : ℕ} (N : ℕ) (eO : 𝓞 (CyclotomicField m ℚ) ≃+* 𝓞 (CyclotomicField m ℚ)) :
    CycAway m N →+* CycAway m N :=
  IsLocalization.lift (M := Submonoid.powers (N : 𝓞 (CyclotomicField m ℚ)))
    (g := (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N)).comp (eO : 𝓞 _ →+* 𝓞 _))
    fun y ↦ by
      obtain ⟨k, hk⟩ := y.2
      change IsUnit (algebraMap (𝓞 _) (CycAway m N) (eO y.1))
      rw [← hk, map_pow, map_natCast, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (N : 𝓞 _)).pow k

@[simp]
lemma awayLiftRingEquiv_algebraMap {m : ℕ} (N : ℕ)
    (eO : 𝓞 (CyclotomicField m ℚ) ≃+* 𝓞 (CyclotomicField m ℚ)) (a : 𝓞 (CyclotomicField m ℚ)) :
    awayLiftRingEquiv N eO (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a) =
      algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (eO a) :=
  IsLocalization.lift_eq _ a

omit [NeZero m] in
lemma away_hom_comp_eq_id (N : ℕ)
    (eO₁ eO₂ : 𝓞 (CyclotomicField m ℚ) ≃+* 𝓞 (CyclotomicField m ℚ))
    (hinv : ∀ a, eO₁ (eO₂ a) = a) (x : CycAway m N) :
    awayLiftRingEquiv N eO₁ (awayLiftRingEquiv N eO₂ x) = x := by
  obtain ⟨r, a, hx⟩ := IsLocalization.Away.surj (N : 𝓞 (CyclotomicField m ℚ)) x
  refine ((IsLocalization.Away.algebraMap_isUnit
      (N : 𝓞 (CyclotomicField m ℚ))).pow r).mul_right_cancel ?_
  calc awayLiftRingEquiv N eO₁ (awayLiftRingEquiv N eO₂ x) *
          (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (N : 𝓞 _)) ^ r
      = awayLiftRingEquiv N eO₁ (awayLiftRingEquiv N eO₂
          (x * (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (N : 𝓞 _)) ^ r)) := by
          simp only [map_mul, map_pow, map_natCast]
    _ = algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) a := by
          rw [hx]; simp only [awayLiftRingEquiv_algebraMap, hinv]
    _ = x * (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m N) (N : 𝓞 _)) ^ r := hx.symm

/-- Induced `Gal(K/ℚ)` ring automorphism on `Localization.Away (N : 𝓞 K)`. -/
def galAwayEquiv (N : ℕ) (σ : Gal(CyclotomicField m ℚ/ℚ)) : CycAway m N ≃+* CycAway m N :=
  let eO : 𝓞 (CyclotomicField m ℚ) ≃+* 𝓞 (CyclotomicField m ℚ) := ringOfIntegersAlgEquiv σ
  { toFun := awayLiftRingEquiv N eO
    invFun := awayLiftRingEquiv N eO.symm
    left_inv := away_hom_comp_eq_id N eO.symm eO eO.symm_apply_apply
    right_inv := away_hom_comp_eq_id N eO eO.symm eO.apply_symm_apply
    map_mul' := (awayLiftRingEquiv N eO).map_mul
    map_add' := (awayLiftRingEquiv N eO).map_add }

omit [NeZero m] in
lemma awayLift_galAwayEquiv (N : ℕ) (hN : N ≠ 0) (σ : Gal(CyclotomicField m ℚ/ℚ))
    (x : CycAway m N) :
    awayLift (m := m) N hN (galAwayEquiv N σ x) = σ (awayLift (m := m) N hN x) := by
  obtain ⟨r, a, hx⟩ := IsLocalization.Away.surj (N : 𝓞 (CyclotomicField m ℚ)) x
  apply mul_right_cancel₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr hN))
  calc awayLift (m := m) N hN (galAwayEquiv N σ x) * (N : CyclotomicField m ℚ) ^ r
      = awayLift (m := m) N hN (galAwayEquiv N σ (algebraMap _ (CycAway m N) a)) := by
        rw [← hx, map_natCast, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    _ = σ (awayLift (m := m) N hN (x * (algebraMap _ (CycAway m N)
          (N : 𝓞 (CyclotomicField m ℚ))) ^ r)) := by
        simp only [galAwayEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
          awayLiftRingEquiv_algebraMap, awayLift_algebraMap, hx]
        rfl
    _ = σ (awayLift (m := m) N hN x) * (N : CyclotomicField m ℚ) ^ r := by
        rw [map_natCast, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]

end AwayCyclotomic

section CyclotomicModelInst

abbrev awayIntegersModule {m : ℕ} [NeZero m] (N : ℕ) {Y_O : Scheme.{0}}
    (toBase : Y_O ⟶ Spec (.of (Localization.Away (N : 𝓞 (CyclotomicField m ℚ)))))
    (ℒ_O : InvertibleSheaf Y_O) :
    Module (𝓞 (CyclotomicField m ℚ)) Γ(ℒ_O.obj, ⊤) :=
  let O_N := Localization.Away (N : 𝓞 (CyclotomicField m ℚ))
  letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
  letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
  Module.compHom Γ(ℒ_O.obj, ⊤) (algebraMap (𝓞 (CyclotomicField m ℚ)) O_N)

/-- Cyclotomic minimal compactification package over `O_N = ℤ[1/N, ζ_m] = Localization.Away N`
with `L = Γ(ℒ_O.obj, ⊤)`, finite `O_N`-generation + generator `q`-expansion denominator bounds,
cusp restriction `cM`, complex analytic comparison `an`, diamond operators `diaK`, and `Gal(K/ℚ)`
semilinear action `galL`. -/
structure RMCyclotomicMinCompactData {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (m : ℕ) [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ] : Type 2 where
  N : ℕ
  hN : N ≠ 0
  Y_O : Scheme.{0}
  toBase : Y_O ⟶ Spec (.of (Localization.Away (N : 𝓞 (CyclotomicField m ℚ))))
  ℒ_O : InvertibleSheaf Y_O
  qO :
    let O_N := Localization.Away (N : 𝓞 (CyclotomicField m ℚ))
    letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
    letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    Γ(ℒ_O.obj, ⊤) →ₗ[O_N] QExpansion F O_N
  hqO_inj : Function.Injective qO
  d : ℕ
  gens : Fin d → Γ(ℒ_O.obj, ⊤)
  hgens_span :
    let O_N := Localization.Away (N : 𝓞 (CyclotomicField m ℚ))
    letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
    letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    Submodule.span O_N (Set.range gens) = ⊤
  hgens_bdd : ∀ j : Fin d, ∃ r : ℕ,
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
      algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).1 𝔪) ∧
    (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
      algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).2 cl)
  C : Type
  [instAddC : AddCommGroup C]
  [instModC : Module (CyclotomicField m ℚ) C]
  cM :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] C
  an :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ] ModularForms (F := F) k (K1 𝔫)
  han_surj : Function.Surjective an
  han_qExp :
    let K := CyclotomicField m ℚ
    let O_N := Localization.Away (N : 𝓞 K)
    letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
    letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
    letI := awayIntegersModule N toBase ℒ_O
    let qL : Γ(ℒ_O.obj, ⊤) →ₗ[𝓞 K] QExpansion F K :=
      { toFun := fun l ↦ QExpansion.map (awayLift (m := m) N hN) (qO l)
        map_add' := fun l₁ l₂ ↦ by ext 𝔪 <;> simp [qO.map_add, map_add]
        map_smul' := fun a l ↦ by
          change QExpansion.map (awayLift (m := m) N hN)
              (qO ((algebraMap (𝓞 K) O_N a) • l)) =
            a • QExpansion.map (awayLift (m := m) N hN) (qO l)
          rw [qO.map_smul]
          have hsm : QExpansion.map (awayLift (m := m) N hN) (algebraMap (𝓞 K) O_N a • qO l) =
              awayLift (m := m) N hN (algebraMap (𝓞 K) O_N a) •
                QExpansion.map (awayLift (m := m) N hN) (qO l) :=
            (QExpansion.mapSemilinear (F := F) (awayLift (m := m) N hN)).map_smulₛₗ
              (algebraMap (𝓞 K) O_N a) (qO l)
          change QExpansion.map (awayLift (m := m) N hN) (algebraMap (𝓞 K) O_N a • qO l) =
            a • QExpansion.map (awayLift (m := m) N hN) (qO l)
          rw [hsm, awayLift_algebraMap, algebraMap_smul] }
    ∀ (c : ℂ) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      qExp P k (an (c ⊗ₜ[K] x)).1 =
        c • QExpansion.map (algebraMap K ℂ) (qExpTensorMap qL x)
  han_cusp :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      (an z).1 ∈ CuspForms k (K1 𝔫) → LinearMap.lTensor ℂ cM z = 0
  hker_cusp :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ x ∈ cM.ker, (an (1 ⊗ₜ[K] x)).1 ∈ CuspForms k (K1 𝔫)
  diaK :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    idealsPrimeTo (narrowRayModulus 𝔫) →
      (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))
  han_diamond :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      diamond 𝔫 𝔞 (an (1 ⊗ₜ[K] x)).1 = (an (1 ⊗ₜ[K] diaK 𝔞 x)).1
  galL : Gal(CyclotomicField m ℚ/ℚ) → Γ(ℒ_O.obj, ⊤) →+ Γ(ℒ_O.obj, ⊤)
  hgal_smul :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : Γ(ℒ_O.obj, ⊤)),
      galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l
  hgal_qO : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (l : Γ(ℒ_O.obj, ⊤)),
    qO (galL σ l) = QExpansion.map (galAwayEquiv N σ).toRingHom (qO l)
  hgal_cusp :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (σ : Gal(K/ℚ)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      x ∈ cM.ker → tensorGalAct galL hgal_smul σ x ∈ cM.ker
  hgal_diamond :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (σ : Gal(K/ℚ)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      diaK 𝔞 (tensorGalAct galL hgal_smul σ x) =
        tensorGalAct galL hgal_smul σ (diaK 𝔞 x)

attribute [instance] RMCyclotomicMinCompactData.instAddC RMCyclotomicMinCompactData.instModC

/-- Instantiate `RMConcreteCyclotomicModelInput P k 𝔫 m` from `RMCyclotomicMinCompactData`,
deriving `hqL_inj`, uniform `N^r`-denominator boundedness `hqL_bdd` from finite `O_N`-generation,
and Galois equivariance `hgal_qL` via `awayLift_galAwayEquiv`. -/
def RMCyclotomicMinCompactData.toConcreteCyclotomicModelInput {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {m : ℕ} [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ]
    (D : RMCyclotomicMinCompactData P k 𝔫 m) :
    RMConcreteCyclotomicModelInput P k 𝔫 m :=
  let K := CyclotomicField m ℚ
  let O_N := Localization.Away (D.N : 𝓞 K)
  letI : D.Y_O.Over (Spec (.of O_N)) := ⟨D.toBase⟩
  letI : Module O_N Γ(D.ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N D.ℒ_O.obj ⊤
  letI : Module (𝓞 K) Γ(D.ℒ_O.obj, ⊤) := awayIntegersModule D.N D.toBase D.ℒ_O
  let qL : Γ(D.ℒ_O.obj, ⊤) →ₗ[𝓞 K] QExpansion F K :=
    { toFun := fun l ↦ QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l)
      map_add' := fun l₁ l₂ ↦ by ext 𝔪 <;> simp [D.qO.map_add, map_add]
      map_smul' := fun a l ↦ by
        change QExpansion.map (awayLift (m := m) D.N D.hN)
            (D.qO ((algebraMap (𝓞 K) O_N a) • l)) =
          a • QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l)
        rw [D.qO.map_smul]
        have hsm : QExpansion.map (awayLift (m := m) D.N D.hN)
              (algebraMap (𝓞 K) O_N a • D.qO l) =
            awayLift (m := m) D.N D.hN (algebraMap (𝓞 K) O_N a) •
              QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l) :=
          (QExpansion.mapSemilinear (F := F) (awayLift (m := m) D.N D.hN)).map_smulₛₗ
            (algebraMap (𝓞 K) O_N a) (D.qO l)
        change QExpansion.map (awayLift (m := m) D.N D.hN) (algebraMap (𝓞 K) O_N a • D.qO l) =
          a • QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l)
        rw [hsm, awayLift_algebraMap, algebraMap_smul] }
  { N := D.N
    hN := D.hN
    L := Γ(D.ℒ_O.obj, ⊤)
    instAddL := inferInstance
    instModL := inferInstance
    qL := qL
    hqL_inj := fun l₁ l₂ hl ↦ D.hqO_inj <| by
      ext 𝔪
      · exact awayLift_injective D.N D.hN (congrArg (fun q ↦ q.1 𝔪) hl)
      · exact awayLift_injective D.N D.hN (congrArg (fun q ↦ q.2 𝔪) hl)
    hqL_bdd := fun l ↦ by
      have hl_mem : l ∈ Submodule.span O_N (Set.range D.gens) := by rw [D.hgens_span]; trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O_N).mp hl_mem
      have hcr : ∀ j : Fin D.d, ∃ s : ℕ, ∃ a : 𝓞 K,
          algebraMap (𝓞 K) O_N a = (D.N : O_N) ^ s * c j := fun j ↦ by
        obtain ⟨s, a, ha⟩ := IsLocalization.Away.surj (D.N : 𝓞 K) (c j)
        exact ⟨s, a, by simpa [map_natCast, mul_comm] using ha.symm⟩
      let s_max : ℕ := Finset.univ.sup fun j ↦ (hcr j).choose
      let r_max : ℕ := Finset.univ.sup fun j ↦ (D.hgens_bdd j).choose
      have hclear : ∀ (comp : QExpansion F O_N →+ O_N)
          (hcomp_smul : ∀ (a : O_N) x, comp (a • x) = a * comp x)
          (hbd : ∀ j, ∃ a : 𝓞 K, algebraMap (𝓞 K) O_N a =
            (D.N : O_N) ^ (D.hgens_bdd j).choose * comp (D.qO (D.gens j))),
          ∃ a : 𝓞 K, (a : K) = (D.N : K) ^ (s_max + r_max) *
            awayLift (m := m) D.N D.hN (comp (D.qO l)) := by
        intro comp hcomp_smul hbd
        have hsum : (D.N : K) ^ (s_max + r_max) *
              awayLift (m := m) D.N D.hN (comp (D.qO l)) =
            ∑ j : Fin D.d, (((D.N : 𝓞 K) ^ (s_max - (hcr j).choose) * (hcr j).choose_spec.choose *
              (D.N : 𝓞 K) ^ (r_max - (D.hgens_bdd j).choose) * (hbd j).choose : 𝓞 K) : K) := by
          rw [← hc, map_sum, map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hs_le : (hcr j).choose ≤ s_max :=
            Finset.le_sup (f := fun k ↦ (hcr k).choose) (Finset.mem_univ j)
          have hr_le : (D.hgens_bdd j).choose ≤ r_max :=
            Finset.le_sup (f := fun k ↦ (D.hgens_bdd k).choose) (Finset.mem_univ j)
          have ha1 := congrArg (awayLift (m := m) D.N D.hN) (hcr j).choose_spec.choose_spec
          have ha2 := congrArg (awayLift (m := m) D.N D.hN) (hbd j).choose_spec
          rw [awayLift_algebraMap] at ha1 ha2
          simp only [map_mul, map_pow, map_natCast] at ha1 ha2
          have hpow1 : (D.N : K) ^ s_max =
              (D.N : K) ^ (s_max - (hcr j).choose) * (D.N : K) ^ (hcr j).choose := by
            rw [← pow_add, Nat.sub_add_cancel hs_le]
          have hpow2 : (D.N : K) ^ r_max =
              (D.N : K) ^ (r_max - (D.hgens_bdd j).choose) *
                (D.N : K) ^ (D.hgens_bdd j).choose := by
            rw [← pow_add, Nat.sub_add_cancel hr_le]
          rw [D.qO.map_smul, hcomp_smul, map_mul]; push_cast
          rw [pow_add, hpow1, hpow2]
          calc (D.N : K) ^ (s_max - (hcr j).choose) * (D.N : K) ^ (hcr j).choose *
                  ((D.N : K) ^ (r_max - (D.hgens_bdd j).choose) *
                    (D.N : K) ^ (D.hgens_bdd j).choose) *
                  (awayLift (m := m) D.N D.hN (c j) *
                    awayLift (m := m) D.N D.hN (comp (D.qO (D.gens j))))
              = (D.N : K) ^ (s_max - (hcr j).choose) *
                    ((D.N : K) ^ (hcr j).choose * awayLift (m := m) D.N D.hN (c j)) *
                  (D.N : K) ^ (r_max - (D.hgens_bdd j).choose) *
                    ((D.N : K) ^ (D.hgens_bdd j).choose *
                      awayLift (m := m) D.N D.hN (comp (D.qO (D.gens j)))) := by ring
            _ = _ := by rw [← ha1, ← ha2]
        refine ⟨∑ j : Fin D.d, (D.N : 𝓞 K) ^ (s_max - (hcr j).choose) * (hcr j).choose_spec.choose *
            (D.N : 𝓞 K) ^ (r_max - (D.hgens_bdd j).choose) * (hbd j).choose, ?_⟩
        push_cast; exact hsum.symm
      refine ⟨s_max + r_max,
        fun 𝔪 ↦ hclear ⟨⟨fun q ↦ q.1 𝔪, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
          (fun j ↦ (D.hgens_bdd j).choose_spec.1 𝔪),
        fun cl ↦ hclear ⟨⟨fun q ↦ q.2 cl, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
          (fun j ↦ (D.hgens_bdd j).choose_spec.2 cl)⟩
    C := D.C
    instAddC := D.instAddC
    instModC := D.instModC
    cM := D.cM
    an := D.an
    han_surj := D.han_surj
    han_qExp := D.han_qExp
    han_cusp := D.han_cusp
    hker_cusp := D.hker_cusp
    diaK := D.diaK
    han_diamond := D.han_diamond
    galL := D.galL
    hgal_smul := D.hgal_smul
    hgal_qL := fun σ l ↦ by
      ext 𝔪
      · rw [show (qL (D.galL σ l)).1 𝔪 = awayLift D.N D.hN ((D.qO (D.galL σ l)).1 𝔪) from rfl,
          congrArg (fun q ↦ q.1 𝔪) (D.hgal_qO σ l)]
        exact awayLift_galAwayEquiv D.N D.hN σ ((D.qO l).1 𝔪)
      · rw [show (qL (D.galL σ l)).2 𝔪 = awayLift D.N D.hN ((D.qO (D.galL σ l)).2 𝔪) from rfl,
          congrArg (fun q ↦ q.2 𝔪) (D.hgal_qO σ l)]
        exact awayLift_galAwayEquiv D.N D.hN σ ((D.qO l).2 𝔪)
    hgal_cusp := D.hgal_cusp
    hgal_diamond := D.hgal_diamond }

/-- Derives `HMFClause1Prop F ∧ HMFDiamondRatProp F` from a family of `RMCyclotomicMinCompactData`
via `RMConcreteGaloisModel.clause1_and_diamondRat_of_concreteGaloisModel`. -/
theorem clause1_and_diamondRat_of_cyclotomicMinCompact {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (m : PolarizationData F → ℤ → (Ideal (𝓞 F))⁰ → ℕ)
    [∀ P k 𝔫, NeZero (m P k 𝔫)]
    [∀ P k 𝔫, Algebra (CyclotomicField (m P k 𝔫) ℚ) ℂ]
    (hD : ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰),
      RMCyclotomicMinCompactData P k 𝔫 (m P k 𝔫)) :
    HMFClause1Prop F ∧ HMFDiamondRatProp F :=
  clause1_and_diamondRat_of_concreteGaloisModel fun P k hk 𝔫 ↦
    (hD P k hk 𝔫).toConcreteCyclotomicModelInput.toConcreteGaloisModelInput

end CyclotomicModelInst

end Lib.HilbertModularForms.Geometry.Engine
