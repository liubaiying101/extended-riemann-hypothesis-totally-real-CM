module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalMul
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQExp
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalQMaps
import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Global Tensor Multiplication, Positive Powers, `Aut(ℂ / K_glob)`-Action, and Finiteness (`GlobalTensorMul`)

Lifts M2's `mulLFull`, `galLFull`, `anFullEquiv`, and `finite_globalSections_L0Ext` to
`MFull P 𝔫 d := K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d` and `ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section GlobalMulAndPow

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Global `K_glob`-space `K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob`. -/
abbrev MFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) : Type :=
  K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob

/-- Degree cast on `MFull` along `d₁ = d₂`. -/
def castMFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    MFull P 𝔫 d₁ ≃ₗ[K_glob P 𝔫] MFull P 𝔫 d₂ := by
  subst h; exact LinearEquiv.refl _ _

/-- Degree cast on `ℂ ⊗[K_glob] MFull` along `d₁ = d₂`. -/
def castMFullℂ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₁) ≃ₗ[ℂ] (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₂) := by
  subst h; letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact LinearEquiv.refl _ _

lemma castMFullℂ_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (c : ℂ) (m : MFull P 𝔫 d₁) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    castMFullℂ P 𝔫 h (c ⊗ₜ[K_glob P 𝔫] m) = c ⊗ₜ[K_glob P 𝔫] castMFull P 𝔫 h m := by
  subst h; rfl

lemma anFullEquiv_cast (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (h : d₁ = d₂) (hd₁ : 0 < d₁)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₁) (cl : NarrowClassGroup F) :
    (anFullEquiv hF P 𝔫 (h ▸ hd₁) (castMFullℂ P 𝔫 h z) cl).1 =
      (anFullEquiv hF P 𝔫 hd₁ z cl).1 := by
  subst h; rfl

/-- `K_glob`-bilinear multiplication on `MFull`. -/
def mulLFull_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ) :
    MFull P 𝔫 d₁ →ₗ[K_glob P 𝔫] MFull P 𝔫 d₂ →ₗ[K_glob P 𝔫] MFull P 𝔫 (d₁ + d₂) :=
  baseChangeBilinear (O_glob P 𝔫) (K_glob P 𝔫) (mulLFull P 𝔫 d₁ d₂)

lemma mulLFull_K_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (k₁ k₂ : K_glob P 𝔫) (l₁ : LFull P 𝔫 d₁) (l₂ : LFull P 𝔫 d₂) :
    mulLFull_K P 𝔫 d₁ d₂ (k₁ ⊗ₜ[O_glob P 𝔫] l₁) (k₂ ⊗ₜ[O_glob P 𝔫] l₂) =
      (k₁ * k₂) ⊗ₜ[O_glob P 𝔫] mulLFull P 𝔫 d₁ d₂ l₁ l₂ :=
  baseChangeBilinear_tmul (O_glob P 𝔫) (K_glob P 𝔫) (mulLFull P 𝔫 d₁ d₂) k₁ k₂ l₁ l₂

/-- `ℂ`-bilinear multiplication on `ℂ ⊗[K_glob] MFull`. -/
def mulLFull_ℂ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₁) →ₗ[ℂ]
      (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₂) →ₗ[ℂ]
        (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 (d₁ + d₂)) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  baseChangeBilinear (K_glob P 𝔫) ℂ (mulLFull_K P 𝔫 d₁ d₂)

lemma mulLFull_ℂ_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (c₁ c₂ : ℂ) (m₁ : MFull P 𝔫 d₁) (m₂ : MFull P 𝔫 d₂) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    mulLFull_ℂ P 𝔫 d₁ d₂ (c₁ ⊗ₜ[K_glob P 𝔫] m₁) (c₂ ⊗ₜ[K_glob P 𝔫] m₂) =
      (c₁ * c₂) ⊗ₜ[K_glob P 𝔫] mulLFull_K P 𝔫 d₁ d₂ m₁ m₂ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact baseChangeBilinear_tmul (K_glob P 𝔫) ℂ (mulLFull_K P 𝔫 d₁ d₂) c₁ c₂ m₁ m₂

lemma anFullEquiv_mul (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ (z₁ : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₁) (z₂ : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₂)
      (cl : NarrowClassGroup F) (τ : HilbertHalfSpace F),
      (anFullEquiv hF P 𝔫 (add_pos hd₁ hd₂) (mulLFull_ℂ P 𝔫 d₁ d₂ z₁ z₂) cl).1 τ =
        (anFullEquiv hF P 𝔫 hd₁ z₁ cl).1 τ * (anFullEquiv hF P 𝔫 hd₂ z₂ cl).1 τ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z₁ z₂ cl τ
  induction z₁ using TensorProduct.inductionOn with
  | tmul c₁ m₁ =>
    induction m₁ using TensorProduct.inductionOn with
    | tmul k₁ l₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul c₂ m₂ =>
        induction m₂ using TensorProduct.inductionOn with
        | tmul k₂ l₂ =>
          rw [mulLFull_ℂ_tmul, mulLFull_K_tmul, anFullEquiv_proj, anFullEquiv_proj,
            anFullEquiv_proj]
          change (anCompEquiv hF P 𝔫 (add_pos hd₁ hd₂) cl
              (mulLComp_ℂ P 𝔫 d₁ d₂ cl
                (c₁ ⊗ₜ[K_glob P 𝔫] (k₁ ⊗ₜ[O_glob P 𝔫] l₁ cl))
                (c₂ ⊗ₜ[K_glob P 𝔫] (k₂ ⊗ₜ[O_glob P 𝔫] l₂ cl)))).1 τ = _
          exact anCompEquiv_mul hF P 𝔫 hd₁ hd₂ cl _ _ τ
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, Submodule.coe_add, hu, hv,
            mul_add]
      | add u v hu hv =>
        simp only [map_add, Pi.add_apply, Submodule.coe_add, hu, hv, mul_add]
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, Pi.add_apply,
        Submodule.coe_add, hu, hv, add_mul]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, Submodule.coe_add, hu, hv, add_mul]

/-- `Gal(K_glob/ℚ)`-action on `MFull P 𝔫 d_glob`. -/
def galLFull_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) : MFull P 𝔫 d_glob →+ MFull P 𝔫 d_glob :=
  tensorGalAct (galLFull P 𝔫 d_glob) (galLFull_smul P 𝔫 d_glob) σ

lemma galLFull_K_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (k : K_glob P 𝔫) (l : LFull P 𝔫 d_glob) :
    galLFull_K P 𝔫 d_glob σ (k ⊗ₜ[O_glob P 𝔫] l) = σ k ⊗ₜ[O_glob P 𝔫] galLFull P 𝔫 d_glob σ l :=
  tensorGalAct_tmul _ _ σ k l

lemma galLFull_K_cast (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (σ : Gal(K_glob P 𝔫/ℚ)) (m : MFull P 𝔫 d₁) :
    galLFull_K P 𝔫 d₂ σ (castMFull P 𝔫 h m) = castMFull P 𝔫 h (galLFull_K P 𝔫 d₁ σ m) := by
  subst h; rfl

lemma galLFull_K_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (m₁ : MFull P 𝔫 d₁) (m₂ : MFull P 𝔫 d₂) :
    galLFull_K P 𝔫 (d₁ + d₂) σ (mulLFull_K P 𝔫 d₁ d₂ m₁ m₂) =
      mulLFull_K P 𝔫 d₁ d₂ (galLFull_K P 𝔫 d₁ σ m₁) (galLFull_K P 𝔫 d₂ σ m₂) := by
  induction m₁ using TensorProduct.inductionOn with
  | tmul k₁ l₁ =>
    induction m₂ using TensorProduct.inductionOn with
    | tmul k₂ l₂ =>
      rw [mulLFull_K_tmul, galLFull_K_tmul, galLFull_K_tmul, galLFull_K_tmul, mulLFull_K_tmul,
        map_mul, galLFull_mul]
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | add u v hu hv =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hu, hv]

lemma qLFull_K_gal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (m : MFull P 𝔫 d_glob) :
    qLFull_K P 𝔫 d_glob (galLFull_K P 𝔫 d_glob σ m) =
      QExpansion.map σ.toRingHom (qLFull_K P 𝔫 d_glob m) := by
  induction m using TensorProduct.inductionOn with
  | tmul k l =>
    rw [galLFull_K_tmul, qLFull_K_tmul, qLFull_K_tmul, qLFull_gal]
    ext <;> simp [QExpansion.map, map_mul]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

lemma qLFull_K_bddDenom (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (m : MFull P 𝔫 d_glob) :
    ∃ d : ℤ, d ≠ 0 ∧
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (d : K_glob P 𝔫) * (qLFull_K P 𝔫 d_glob m).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : O_glob P 𝔫, (a : K_glob P 𝔫) = (d : K_glob P 𝔫) * (qLFull_K P 𝔫 d_glob m).2 cl) :=
  qExp_bddDenom_of_tensor_ringOfIntegers (qLFull P 𝔫 d_glob) (hbdd_qLFull P 𝔫 d_glob)
    (qLFull_K P 𝔫 d_glob) (qLFull_K_tmul P 𝔫 d_glob) m

/-- `(n + 1)`-th power on `MFull P 𝔫 d` landing in degree `(n + 1) * d`. -/
def powPosLFull_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d : ℕ) :
    (n : ℕ) → MFull P 𝔫 d → MFull P 𝔫 ((n + 1) * d)
  | 0, m => castMFull P 𝔫 (one_mul d).symm m
  | n + 1, m =>
      castMFull P 𝔫 (by ring : d + (n + 1) * d = (n + 1 + 1) * d)
        (mulLFull_K P 𝔫 d ((n + 1) * d) m (powPosLFull_K P 𝔫 d n m))

/-- `(n + 1)`-th power on `ℂ ⊗[K_glob] MFull P 𝔫 d` landing in degree `(n + 1) * d`. -/
def powPosLFull_ℂ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d : ℕ) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (n : ℕ) → (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d) → (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 ((n + 1) * d))
  | 0, z => castMFullℂ P 𝔫 (one_mul d).symm z
  | n + 1, z =>
      castMFullℂ P 𝔫 (by ring : d + (n + 1) * d = (n + 1 + 1) * d)
        (mulLFull_ℂ P 𝔫 d ((n + 1) * d) z (powPosLFull_ℂ P 𝔫 d n z))

lemma powPosLFull_ℂ_one_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d n : ℕ)
    (m : MFull P 𝔫 d) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    powPosLFull_ℂ P 𝔫 d n ((1 : ℂ) ⊗ₜ[K_glob P 𝔫] m) =
      (1 : ℂ) ⊗ₜ[K_glob P 𝔫] powPosLFull_K P 𝔫 d n m := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  induction n with
  | zero => exact castMFullℂ_tmul P 𝔫 (one_mul d).symm 1 m
  | succ n ih =>
    dsimp only [powPosLFull_ℂ, powPosLFull_K]
    rw [ih, mulLFull_ℂ_tmul, one_mul, castMFullℂ_tmul]

lemma galLFull_K_powPos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d n : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (m : MFull P 𝔫 d) :
    galLFull_K P 𝔫 ((n + 1) * d) σ (powPosLFull_K P 𝔫 d n m) =
      powPosLFull_K P 𝔫 d n (galLFull_K P 𝔫 d σ m) := by
  induction n with
  | zero => exact galLFull_K_cast P 𝔫 (one_mul d).symm σ m
  | succ n ih =>
    dsimp only [powPosLFull_K]
    rw [galLFull_K_cast, galLFull_K_mul, ih]

lemma anFullEquiv_powPos (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d) (cl : NarrowClassGroup F) (τ : HilbertHalfSpace F),
      (anFullEquiv hF P 𝔫 (Nat.mul_pos (Nat.succ_pos n) hd)
        (powPosLFull_ℂ P 𝔫 d n z) cl).1 τ =
        (anFullEquiv hF P 𝔫 hd z cl).1 τ ^ (n + 1) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z cl τ
  induction n with
  | zero =>
    dsimp only [powPosLFull_ℂ]
    rw [pow_one]
    exact congrFun (anFullEquiv_cast hF P 𝔫 (one_mul d).symm hd z cl) τ
  | succ n ih =>
    dsimp only [powPosLFull_ℂ]
    have hadd : 0 < d + (n + 1) * d := add_pos hd (Nat.mul_pos (Nat.succ_pos n) hd)
    have heq : d + (n + 1) * d = (n + 1 + 1) * d := by ring
    have hcast := congrFun (anFullEquiv_cast hF P 𝔫 heq hadd
      (mulLFull_ℂ P 𝔫 d ((n + 1) * d) z (powPosLFull_ℂ P 𝔫 d n z)) cl) τ
    rw [hcast, anFullEquiv_mul hF P 𝔫 hd (Nat.mul_pos (Nat.succ_pos n) hd), ih, ← pow_succ']

/-- `Aut(ℂ / K)` semilinear action `c ⊗ₜ m ↦ σ c ⊗ₜ m` on `ℂ ⊗[K] M`. -/
def autTensorAction {K M : Type*} [Field K] [Algebra K ℂ] [AddCommGroup M] [Module K M]
    (σ : ℂ ≃ₐ[K] ℂ) : (ℂ ⊗[K] M) →+ (ℂ ⊗[K] M) :=
  TensorProduct.liftAddHom
    { toFun := fun c ↦
        { toFun := fun m ↦ σ c ⊗ₜ[K] m
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _ }
      map_zero' := by ext m; simp
      map_add' := fun _ _ ↦ by ext m; simp [map_add, TensorProduct.add_tmul] }
    fun k c m ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def, map_mul, σ.commutes]
      rw [← Algebra.smul_def, TensorProduct.smul_tmul]

@[simp] lemma autTensorAction_tmul {K M : Type*} [Field K] [Algebra K ℂ] [AddCommGroup M]
    [Module K M] (σ : ℂ ≃ₐ[K] ℂ) (c : ℂ) (m : M) :
    autTensorAction σ (c ⊗ₜ[K] m) = σ c ⊗ₜ[K] m := by
  simp [autTensorAction]

lemma autTensorAction_smul {K M : Type*} [Field K] [Algebra K ℂ] [AddCommGroup M]
    [Module K M] (σ : ℂ ≃ₐ[K] ℂ) (a : ℂ) (z : ℂ ⊗[K] M) :
    autTensorAction σ (a • z) = σ a • autTensorAction σ z := by
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, autTensorAction_tmul, autTensorAction_tmul,
      map_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]

lemma autTensorAction_cast (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (σ : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ≃ₐ[K_glob P 𝔫] ℂ)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₁) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    autTensorAction σ (castMFullℂ P 𝔫 h z) = castMFullℂ P 𝔫 h (autTensorAction σ z) := by
  subst h; rfl

lemma autTensorAction_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (σ : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ≃ₐ[K_glob P 𝔫] ℂ) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ (z₁ : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₁) (z₂ : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d₂),
      autTensorAction σ (mulLFull_ℂ P 𝔫 d₁ d₂ z₁ z₂) =
        mulLFull_ℂ P 𝔫 d₁ d₂ (autTensorAction σ z₁) (autTensorAction σ z₂) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z₁ z₂
  induction z₁ using TensorProduct.inductionOn with
  | tmul c₁ m₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | tmul c₂ m₂ =>
      rw [mulLFull_ℂ_tmul, autTensorAction_tmul, autTensorAction_tmul, autTensorAction_tmul,
        mulLFull_ℂ_tmul, map_mul]
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | add u v hu hv =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hu, hv]

lemma autTensorAction_powPos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d n : ℕ)
    (σ : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ≃ₐ[K_glob P 𝔫] ℂ) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d,
      autTensorAction σ (powPosLFull_ℂ P 𝔫 d n z) =
        powPosLFull_ℂ P 𝔫 d n (autTensorAction σ z) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z
  induction n with
  | zero => exact autTensorAction_cast P 𝔫 (one_mul d).symm σ z
  | succ n ih =>
    dsimp only [powPosLFull_ℂ]
    rw [autTensorAction_cast, autTensorAction_mul, ih]

/-- Finite dimensionality of `MFull P 𝔫 d_glob` over `K_glob P 𝔫`, from properness of `Y0Ext_O`. -/
theorem finite_MFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    Module.Finite (K_glob P 𝔫) (MFull P 𝔫 d_glob) := by
  have hcomp (cl : NarrowClassGroup F) : Module.Finite (O_glob P 𝔫) (LComp P 𝔫 d_glob cl) := by
    let ep := ep_fn P 𝔫 cl
    let D := D_cl P 𝔫 d_glob cl
    let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
    let : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    let : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) D).obj ⊤
    have : Module.Finite (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
      finite_globalSections_L0Ext ep D
    have : Module.Finite (O_ext ep) (LExtSec ep D) :=
      Module.Finite.equiv (LExtSec.equivVal ep D).symm
    exact Module.Finite.equiv (LComp.equivTensor P 𝔫 d_glob cl).symm
  have : ∀ cl, Module.Finite (O_glob P 𝔫) (LComp P 𝔫 d_glob cl) := hcomp
  have : Module.Finite (O_glob P 𝔫) (LFull P 𝔫 d_glob) := Module.Finite.pi
  infer_instance

end GlobalMulAndPow

end Lib.HilbertModularForms.Silliman.Rationality.Descent
