module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalEval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Multiplicative Structure on `LComp` / `LFull` (`ExtGlobalMul`)

Defines `baseChangeBilinear`, `O_glob`-bilinear `mulLComp` and `mulLFull`, their `K_glob`- and
`ℂ`-linear lifts `mulLComp_K` and `mulLComp_ℂ`, Galois equivariance `galLFull_mul`, and analytic
multiplicativity `anCompEquiv_mul`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section Multiplication

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Cast `LExtSec` along `D₁ = D₂`. -/
def LExtSec.cast {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    {ep : ExtParams P 𝔫 cl} {D₁ D₂ : ℕ} (h : D₁ = D₂) :
    LExtSec ep D₁ →ₗ[O_ext ep] LExtSec ep D₂ where
  toFun x := h ▸ x
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

def baseChangeBilinear (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    (S ⊗[R] M₁) →ₗ[S] (S ⊗[R] M₂) →ₗ[S] (S ⊗[R] M₃) :=
  let bil : S →ₗ[R] (M₁ →ₗ[R] (S ⊗[R] M₂ →ₗ[S] S ⊗[R] M₃)) :=
    { toFun s₁ :=
        { toFun m₁ := s₁ • LinearMap.baseChange S (B m₁)
          map_add' x y := LinearMap.ext fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul s₂ m₂ =>
              simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, LinearMap.add_apply,
                B.map_add, LinearMap.add_apply, TensorProduct.tmul_add, smul_add]
            | add u v hu hv =>
              simp only [LinearMap.smul_apply, LinearMap.add_apply] at hu hv ⊢
              rw [map_add (LinearMap.baseChange S (B (x + y))), smul_add, hu, hv,
                map_add, map_add, smul_add, smul_add]; abel
          map_smul' r m := LinearMap.ext fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul s₂ m₂ =>
              simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
                map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
              congr 1; simp [Algebra.smul_def, mul_left_comm]
            | add u v hu hv =>
              simp only [RingHom.id_apply, LinearMap.smul_apply] at hu hv ⊢
              rw [map_add, map_add, smul_add, smul_add, hu, hv, ← smul_add r] }
      map_add' a b := LinearMap.ext fun m ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
          add_smul]
      map_smul' r s := LinearMap.ext fun m ↦ LinearMap.ext fun z ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [smul_assoc] }
  { toFun z := TensorProduct.lift bil z
    map_add' _ _ := (TensorProduct.lift bil).map_add _ _
    map_smul' s z := by
      induction z using TensorProduct.inductionOn with
      | tmul s₁ m₁ =>
        simp only [smul_tmul', TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, mul_smul]
        rfl
      | add u v hu hv =>
        simp only [smul_add, map_add] at hu hv ⊢
        rw [hu, hv] }

lemma baseChangeBilinear_tmul (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (s₁ s₂ : S) (m₁ : M₁) (m₂ : M₂) :
    baseChangeBilinear R S B (s₁ ⊗ₜ[R] m₁) (s₂ ⊗ₜ[R] m₂) = (s₁ * s₂) ⊗ₜ[R] B m₁ m₂ := by
  change (s₁ • LinearMap.baseChange S (B m₁)) (s₂ ⊗ₜ[R] m₂) = _
  rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- `O_glob`-bilinear multiplication on `LComp` across degrees `d₁, d₂`. -/
def mulLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) :
    LComp P 𝔫 d₁ cl →ₗ[O_glob P 𝔫] LComp P 𝔫 d₂ cl →ₗ[O_glob P 𝔫] LComp P 𝔫 (d₁ + d₂) cl :=
  let ep := ep_fn P 𝔫 cl
  letI : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  let hD : D_cl P 𝔫 d₁ cl + D_cl P 𝔫 d₂ cl = D_cl P 𝔫 (d₁ + d₂) cl :=
    (D_cl_add P 𝔫 d₁ d₂ cl).symm
  let B₀ : LExtSec ep (D_cl P 𝔫 d₁ cl) →ₗ[O_ext ep]
      LExtSec ep (D_cl P 𝔫 d₂ cl) →ₗ[O_ext ep] LExtSec ep (D_cl P 𝔫 (d₁ + d₂) cl) :=
    (LinearMap.llcomp (O_ext ep) (LExtSec ep (D_cl P 𝔫 d₂ cl)) _ _
      (LExtSec.cast hD)).comp (mulLExtSec ep _ _)
  let B₁ := baseChangeBilinear (O_ext ep) (O_glob P 𝔫) B₀
  let e₁ := (LComp.equivTensor P 𝔫 d₁ cl).toLinearMap
  let e₂ := (LComp.equivTensor P 𝔫 d₂ cl).toLinearMap
  let e₃ := (LComp.equivTensor P 𝔫 (d₁ + d₂) cl).symm.toLinearMap
  { toFun x := e₃.comp ((B₁ (e₁ x)).comp e₂)
    map_add' x y := LinearMap.ext fun z ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, map_add, LinearMap.add_apply]
    map_smul' c x := LinearMap.ext fun z ↦ by
      simp only [RingHom.id_apply, LinearMap.coe_comp, Function.comp_apply, map_smul,
        LinearMap.smul_apply] }

lemma mulLComp_mk (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) (o₁ o₂ : O_glob P 𝔫)
    (s₁ : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₁ cl))
    (s₂ : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₂ cl)) :
    mulLComp P 𝔫 d₁ d₂ cl (mkLComp P 𝔫 d₁ cl o₁ s₁) (mkLComp P 𝔫 d₂ cl o₂ s₂) =
      mkLComp P 𝔫 (d₁ + d₂) cl (o₁ * o₂)
        (LExtSec.cast (D_cl_add P 𝔫 d₁ d₂ cl).symm (mulLExtSec _ _ _ s₁ s₂)) := by
  let ep := ep_fn P 𝔫 cl
  let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  apply LComp.ext
  change ((LComp.equivTensor P 𝔫 (d₁ + d₂) cl).symm
      (baseChangeBilinear (O_ext ep) (O_glob P 𝔫) _
        (o₁ ⊗ₜ[O_ext ep] s₁) (o₂ ⊗ₜ[O_ext ep] s₂))).val = _
  rw [baseChangeBilinear_tmul]; rfl

/-- `O_glob`-bilinear multiplication on `LFull`. -/
def mulLFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ) :
    LFull P 𝔫 d₁ →ₗ[O_glob P 𝔫] LFull P 𝔫 d₂ →ₗ[O_glob P 𝔫] LFull P 𝔫 (d₁ + d₂) where
  toFun l₁ :=
    { toFun l₂ cl := mulLComp P 𝔫 d₁ d₂ cl (l₁ cl) (l₂ cl)
      map_add' x y := funext fun cl ↦ (mulLComp P 𝔫 d₁ d₂ cl (l₁ cl)).map_add (x cl) (y cl)
      map_smul' c x := funext fun cl ↦ (mulLComp P 𝔫 d₁ d₂ cl (l₁ cl)).map_smul c (x cl) }
  map_add' x y := LinearMap.ext fun z ↦ funext fun cl ↦
    congrArg (· (z cl)) ((mulLComp P 𝔫 d₁ d₂ cl).map_add (x cl) (y cl))
  map_smul' c x := LinearMap.ext fun z ↦ funext fun cl ↦
    congrArg (· (z cl)) ((mulLComp P 𝔫 d₁ d₂ cl).map_smul c (x cl))

private lemma galLExtSec_cast {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    {ep : ExtParams P 𝔫 cl} {D₁ D₂ : ℕ} (h : D₁ = D₂) (σ : Gal(K_ext ep/ℚ))
    (x : LExtSec ep D₁) :
    galLExtSec ep D₂ σ (LExtSec.cast h x) = LExtSec.cast h (galLExtSec ep D₁ σ x) := by
  subst h; rfl

lemma galLComp_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) (σ : Gal(K_glob P 𝔫/ℚ))
    (x : LComp P 𝔫 d₁ cl) (y : LComp P 𝔫 d₂ cl) :
    galLComp P 𝔫 (d₁ + d₂) cl σ (mulLComp P 𝔫 d₁ d₂ cl x y) =
      mulLComp P 𝔫 d₁ d₂ cl (galLComp P 𝔫 d₁ cl σ x) (galLComp P 𝔫 d₂ cl σ y) := by
  induction x using LComp.inductionOn with
  | tmul o₁ s₁ =>
    induction y using LComp.inductionOn with
    | tmul o₂ s₂ =>
      rw [mulLComp_mk, galLComp_mk, galLComp_mk, galLComp_mk, mulLComp_mk, map_mul,
        galLExtSec_cast, galLExtSec_tensorMul]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, map_add, map_add]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hx₁, hx₂]

lemma galLFull_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (l₁ : LFull P 𝔫 d₁) (l₂ : LFull P 𝔫 d₂) :
    galLFull P 𝔫 (d₁ + d₂) σ (mulLFull P 𝔫 d₁ d₂ l₁ l₂) =
      mulLFull P 𝔫 d₁ d₂ (galLFull P 𝔫 d₁ σ l₁) (galLFull P 𝔫 d₂ σ l₂) :=
  funext fun cl ↦ galLComp_mul P 𝔫 d₁ d₂ cl σ (l₁ cl) (l₂ cl)

/-- `K_glob`-bilinear multiplication on `K_glob ⊗[O_glob] LComp`. -/
def mulLComp_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) :
    (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₁ cl) →ₗ[K_glob P 𝔫]
      (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₂ cl) →ₗ[K_glob P 𝔫]
        (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 (d₁ + d₂) cl) :=
  baseChangeBilinear (O_glob P 𝔫) (K_glob P 𝔫) (mulLComp P 𝔫 d₁ d₂ cl)

lemma mulLComp_K_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) (k₁ k₂ : K_glob P 𝔫)
    (x₁ : LComp P 𝔫 d₁ cl) (x₂ : LComp P 𝔫 d₂ cl) :
    mulLComp_K P 𝔫 d₁ d₂ cl (k₁ ⊗ₜ[O_glob P 𝔫] x₁) (k₂ ⊗ₜ[O_glob P 𝔫] x₂) =
      (k₁ * k₂) ⊗ₜ[O_glob P 𝔫] mulLComp P 𝔫 d₁ d₂ cl x₁ x₂ :=
  baseChangeBilinear_tmul (O_glob P 𝔫) (K_glob P 𝔫) (mulLComp P 𝔫 d₁ d₂ cl) k₁ k₂ x₁ x₂

/-- `ℂ`-bilinear multiplication on `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp)`. -/
def mulLComp_ℂ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₁ cl)) →ₗ[ℂ]
      (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₂ cl)) →ₗ[ℂ]
        (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 (d₁ + d₂) cl)) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  baseChangeBilinear (K_glob P 𝔫) ℂ (mulLComp_K P 𝔫 d₁ d₂ cl)

lemma mulLComp_ℂ_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) (c₁ c₂ : ℂ)
    (m₁ : K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₁ cl)
    (m₂ : K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₂ cl) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    mulLComp_ℂ P 𝔫 d₁ d₂ cl (c₁ ⊗ₜ[K_glob P 𝔫] m₁) (c₂ ⊗ₜ[K_glob P 𝔫] m₂) =
      (c₁ * c₂) ⊗ₜ[K_glob P 𝔫] mulLComp_K P 𝔫 d₁ d₂ cl m₁ m₂ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact baseChangeBilinear_tmul (K_glob P 𝔫) ℂ (mulLComp_K P 𝔫 d₁ d₂ cl) c₁ c₂ m₁ m₂

private lemma anCompEquiv_mul_pure (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (cl : NarrowClassGroup F) (c₁ c₂ : ℂ) (k₁ k₂ : K_glob P 𝔫) (o₁ o₂ : O_glob P 𝔫)
    (s₁ : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₁ cl))
    (s₂ : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₂ cl)) (τ : HilbertHalfSpace F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (anCompEquiv hF P 𝔫 (add_pos hd₁ hd₂) cl
      (mulLComp_ℂ P 𝔫 d₁ d₂ cl
        (c₁ ⊗ₜ[K_glob P 𝔫] (k₁ ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d₁ cl o₁ s₁))
        (c₂ ⊗ₜ[K_glob P 𝔫] (k₂ ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d₂ cl o₂ s₂)))).1 τ =
      (anCompEquiv hF P 𝔫 hd₁ cl
          (c₁ ⊗ₜ[K_glob P 𝔫] (k₁ ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d₁ cl o₁ s₁))).1 τ *
        (anCompEquiv hF P 𝔫 hd₂ cl
          (c₂ ⊗ₜ[K_glob P 𝔫] (k₂ ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d₂ cl o₂ s₂))).1 τ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  rw [mulLComp_ℂ_tmul, mulLComp_K_tmul, mulLComp_mk,
    anCompEquiv_tmul, anCompEquiv_tmul, anCompEquiv_tmul]
  have hmul := anFun_ℂ_baseSectionC_mul (ep_fn P 𝔫 cl)
    (D_cl_pos P 𝔫 hd₁ cl) (D_cl_pos P 𝔫 hd₂ cl) s₁.val s₂.val
  have hval : (anFun_ℂ (ep_fn P 𝔫 cl) (D_cl_pos P 𝔫 (add_pos hd₁ hd₂) cl)
        (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 (d₁ + d₂) cl)
          (LExtSec.cast (D_cl_add P 𝔫 d₁ d₂ cl).symm (mulLExtSec _ _ _ s₁ s₂)).val)).1 τ =
      (anFun_ℂ (ep_fn P 𝔫 cl) (D_cl_pos P 𝔫 hd₁ cl)
          (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₁ cl) s₁.val)).1 τ *
        (anFun_ℂ (ep_fn P 𝔫 cl) (D_cl_pos P 𝔫 hd₂ cl)
          (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₂ cl) s₂.val)).1 τ := by
    have hfun : ∀ {D' : ℕ} (h : D_cl P 𝔫 d₁ cl + D_cl P 𝔫 d₂ cl = D') (hD' : 0 < D'),
        (anFun_ℂ (ep_fn P 𝔫 cl) hD' (extBaseSectionC (ep_fn P 𝔫 cl) D'
          (LExtSec.cast h (mulLExtSec _ _ _ s₁ s₂)).val)).1 τ =
        (anFun_ℂ (ep_fn P 𝔫 cl) (add_pos (D_cl_pos P 𝔫 hd₁ cl) (D_cl_pos P 𝔫 hd₂ cl))
          (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₁ cl + D_cl P 𝔫 d₂ cl)
            ((HodgeFrame.tensorPowAddIso (L0Ext_O _) _ _).inv.hom.app ⊤
              (mulSections _ _ ⊤ s₁.val s₂.val)))).1 τ := by
      intro D' h _; subst h; rfl
    rw [hfun (D_cl_add P 𝔫 d₁ d₂ cl).symm (D_cl_pos P 𝔫 (add_pos hd₁ hd₂) cl)]
    exact congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) hmul
  dsimp only; rw [hval, map_mul (ιK_glob P 𝔫), map_mul (ιO_glob P 𝔫)]; ring

private lemma anCompEquiv_mul_left_K (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (cl : NarrowClassGroup F) (c₁ c₂ : ℂ) (k₁ k₂ : K_glob P 𝔫) (o₁ : O_glob P 𝔫)
    (s₁ : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d₁ cl)) (x₂ : LComp P 𝔫 d₂ cl)
    (τ : HilbertHalfSpace F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (anCompEquiv hF P 𝔫 (add_pos hd₁ hd₂) cl
      (mulLComp_ℂ P 𝔫 d₁ d₂ cl
        (c₁ ⊗ₜ[K_glob P 𝔫] (k₁ ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d₁ cl o₁ s₁))
        (c₂ ⊗ₜ[K_glob P 𝔫] (k₂ ⊗ₜ[O_glob P 𝔫] x₂)))).1 τ =
      (anCompEquiv hF P 𝔫 hd₁ cl
          (c₁ ⊗ₜ[K_glob P 𝔫] (k₁ ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d₁ cl o₁ s₁))).1 τ *
        (anCompEquiv hF P 𝔫 hd₂ cl
          (c₂ ⊗ₜ[K_glob P 𝔫] (k₂ ⊗ₜ[O_glob P 𝔫] x₂))).1 τ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  induction x₂ using LComp.inductionOn with
  | tmul o₂ s₂ => exact anCompEquiv_mul_pure hF P 𝔫 hd₁ hd₂ cl c₁ c₂ k₁ k₂ o₁ o₂ s₁ s₂ τ
  | add u v hu hv =>
    simp only [TensorProduct.tmul_add, map_add, Submodule.coe_add, Pi.add_apply, hu, hv, mul_add]

lemma anCompEquiv_mul (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ (z₁ : ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₁ cl))
      (z₂ : ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d₂ cl)) (τ : HilbertHalfSpace F),
    (anCompEquiv hF P 𝔫 (add_pos hd₁ hd₂) cl (mulLComp_ℂ P 𝔫 d₁ d₂ cl z₁ z₂)).1 τ =
      (anCompEquiv hF P 𝔫 hd₁ cl z₁).1 τ * (anCompEquiv hF P 𝔫 hd₂ cl z₂).1 τ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z₁ z₂ τ
  induction z₁ using TensorProduct.inductionOn with
  | tmul c₁ m₁ =>
    induction m₁ using TensorProduct.inductionOn with
    | tmul k₁ x₁ =>
      induction x₁ using LComp.inductionOn with
      | tmul o₁ s₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul c₂ m₂ =>
          induction m₂ using TensorProduct.inductionOn with
          | tmul k₂ x₂ =>
            exact anCompEquiv_mul_left_K hF P 𝔫 hd₁ hd₂ cl c₁ c₂ k₁ k₂ o₁ s₁ x₂ τ
          | add u v hu hv =>
            simp only [TensorProduct.tmul_add, map_add, Submodule.coe_add, Pi.add_apply,
              hu, hv, mul_add]
        | add u v hu hv =>
          simp only [map_add, Submodule.coe_add, Pi.add_apply, hu, hv, mul_add]
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, Submodule.coe_add,
          Pi.add_apply, hu, hv, add_mul]
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, Submodule.coe_add,
        Pi.add_apply, hu, hv, add_mul]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, hu, hv, add_mul]

end Multiplication

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
