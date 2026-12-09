module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalL
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Wrapped Global Sections `LExtSec` for `L0Ext_O^{⊗ D}` (`LExtSec`)

Bundles `Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)` with canonical `AddCommGroup`,
`Module (O_ext ep)`, `qLExtSec`, `O_ext ep`-bilinear `mulLExtSec`, and `galLExtSec`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GlobalSectionWrapper

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Global section wrapper for `L0Ext_O ep^{⊗ D}` carrying canonical `AddCommGroup` and
`Module (O_ext ep)` instances. -/
structure LExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : Type where
  val : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)

@[ext] lemma LExtSec.ext {ep : ExtParams P 𝔫 cl} {D : ℕ} {x y : LExtSec ep D}
    (h : x.val = y.val) : x = y := by cases x; cases y; congr

instance instZeroLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : Zero (LExtSec ep D) := ⟨⟨0⟩⟩
instance instAddLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : Add (LExtSec ep D) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNegLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : Neg (LExtSec ep D) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSubLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : Sub (LExtSec ep D) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNatLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : SMul ℕ (LExtSec ep D) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulIntLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : SMul ℤ (LExtSec ep D) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instAddCommGroupLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : AddCommGroup (LExtSec ep D) :=
  Function.Injective.addCommGroup LExtSec.val (fun _ _ h ↦ LExtSec.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    Module (O_ext ep) (LExtSec ep D) :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) _ ⊤
  { smul o x := ⟨o • x.val⟩
    one_smul x := LExtSec.ext (one_smul (O_ext ep) x.val)
    mul_smul a b x := LExtSec.ext (mul_smul a b x.val)
    smul_zero a := LExtSec.ext (smul_zero a)
    smul_add a x y := LExtSec.ext (smul_add a x.val y.val)
    add_smul a b x := LExtSec.ext (add_smul a b x.val)
    zero_smul x := LExtSec.ext (zero_smul (O_ext ep) x.val) }

/-- Wrapped `qOExt` on `LExtSec ep D`. -/
def qLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) : LExtSec ep D →ₗ[O_ext ep] Q0_ext ep :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) _ ⊤
  { toFun s := qOExt ep D s.val
    map_add' x y := (qOExt ep D).map_add x.val y.val
    map_smul' o x := (qOExt ep D).map_smul o x.val }

lemma qLExtSec_injective (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    Function.Injective (qLExtSec ep D) := fun _ _ h ↦
  LExtSec.ext (qOExt_injective ep D h)

/-- `O_ext`-bilinear tensor product of `LExtSec`. -/
def mulLExtSec (ep : ExtParams P 𝔫 cl) (D₁ D₂ : ℕ) :
    LExtSec ep D₁ →ₗ[O_ext ep] LExtSec ep D₂ →ₗ[O_ext ep] LExtSec ep (D₁ + D₂) :=
  let raw : LExtSec ep D₁ → LExtSec ep D₂ → LExtSec ep (D₁ + D₂) := fun s₁ s₂ ↦
    ⟨(HodgeFrame.tensorPowAddIso (L0Ext_O ep) D₁ D₂).inv.hom.app ⊤
      (mulSections _ _ ⊤ s₁.val s₂.val)⟩
  have hq (s₁ : LExtSec ep D₁) (s₂ : LExtSec ep D₂) :
      qLExtSec ep (D₁ + D₂) (raw s₁ s₂) = qLExtSec ep D₁ s₁ * qLExtSec ep D₂ s₂ :=
    qOExt_mul ep D₁ D₂ s₁.val s₂.val
  LinearMap.mk₂ (O_ext ep) raw
    (fun x₁ x₂ y ↦ qLExtSec_injective ep (D₁ + D₂) (by
      rw [map_add, hq, hq, hq, map_add, add_mul]))
    (fun o x y ↦ qLExtSec_injective ep (D₁ + D₂) (by
      rw [map_smul, hq, map_smul, hq, smul_mul_assoc]))
    (fun x y₁ y₂ ↦ qLExtSec_injective ep (D₁ + D₂) (by
      rw [map_add, hq, hq, hq, map_add, mul_add]))
    (fun o x y ↦ qLExtSec_injective ep (D₁ + D₂) (by
      rw [map_smul, hq, map_smul, hq, mul_smul_comm]))

lemma qLExtSec_mul (ep : ExtParams P 𝔫 cl) (D₁ D₂ : ℕ) (x : LExtSec ep D₁) (y : LExtSec ep D₂) :
    qLExtSec ep (D₁ + D₂) (mulLExtSec ep D₁ D₂ x y) = qLExtSec ep D₁ x * qLExtSec ep D₂ y :=
  qOExt_mul ep D₁ D₂ x.val y.val

/-- Wrapped Galois action on `LExtSec ep D`. -/
def galLExtSec (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ : Gal(K_ext ep/ℚ)) :
    LExtSec ep D →+ LExtSec ep D where
  toFun x := ⟨galL ep D σ x.val⟩
  map_zero' := LExtSec.ext (galL ep D σ).map_zero
  map_add' x y := LExtSec.ext ((galL ep D σ).map_add x.val y.val)

lemma galLExtSec_smul (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ : Gal(K_ext ep/ℚ)) (o : O_ext ep)
    (x : LExtSec ep D) :
    galLExtSec ep D σ (o • x) = ringOfIntegersAlgEquiv σ o • galLExtSec ep D σ x :=
  LExtSec.ext (galL_smul ep D σ o x.val)

lemma galLExtSec_id (ep : ExtParams P 𝔫 cl) (D : ℕ) (x : LExtSec ep D) :
    galLExtSec ep D 1 x = x :=
  LExtSec.ext (galL_id ep D x.val)

lemma galLExtSec_mul (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ τ : Gal(K_ext ep/ℚ)) (x : LExtSec ep D) :
    galLExtSec ep D (σ * τ) x = galLExtSec ep D σ (galLExtSec ep D τ x) :=
  LExtSec.ext (galL_mul ep D σ τ x.val)

lemma galLExtSec_tensorMul (ep : ExtParams P 𝔫 cl) (D₁ D₂ : ℕ) (σ : Gal(K_ext ep/ℚ))
    (x : LExtSec ep D₁) (y : LExtSec ep D₂) :
    galLExtSec ep (D₁ + D₂) σ (mulLExtSec ep D₁ D₂ x y) =
      mulLExtSec ep D₁ D₂ (galLExtSec ep D₁ σ x) (galLExtSec ep D₂ σ y) :=
  LExtSec.ext (galL_tensorMul ep D₁ D₂ σ x.val y.val)

lemma qLExtSec_gal (ep : ExtParams P 𝔫 cl) (D : ℕ) (σ : Gal(K_ext ep/ℚ)) (x : LExtSec ep D) :
    qLExtSec ep D (galLExtSec ep D σ x) = mapQ0_ext ep σ (qLExtSec ep D x) :=
  qOExt_galL ep D σ x.val

end GlobalSectionWrapper

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
