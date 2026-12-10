module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.LExtSec
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Global `O_glob`-Section Lattice, `Gal(K_glob/ℚ)`-Action, and `q`-Expansions (`WeightKSubspace`)

1. Base-changes `LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)` to
   `LComp P 𝔫 d_glob cl` (`O_glob ⊗[O_ext] LExtSec`) wrapped as a structure with canonical
   `AddCommGroup` and `Module (O_glob P 𝔫)` instances (`LFull := Π cl, LComp P 𝔫 d_glob cl`).
2. Defines `galLComp`, `galLFull` (`Gal(K_glob/ℚ)`-action), `qLComp`, `qLFull` (`q`-expansions in
   `FormalQSeries F (P.t cl) (K_glob P 𝔫)` and `QExpansion F (K_glob P 𝔫)`), proves Galois
   equivariance `qLFull_gal`, and proves bounded `ℤ`-denominators `hbdd_qLFull`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TauCeti TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GlobalLatticeAndActions

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Component tensor power `D_cl := extIndexInOne (ep_fn cl) * d_cl d_glob cl`. -/
def D_cl (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : ℕ :=
  extIndexInOne (ep_fn P 𝔫 cl) * d_cl P 𝔫 d_glob cl

lemma D_cl_pos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    (cl : NarrowClassGroup F) : 0 < D_cl P 𝔫 d_glob cl :=
  mul_pos (extIndexInOne_pos _) (d_cl_pos P 𝔫 hd cl)

lemma D_cl_add (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d₁ d₂ : ℕ)
    (cl : NarrowClassGroup F) :
    D_cl P 𝔫 (d₁ + d₂) cl = D_cl P 𝔫 d₁ cl + D_cl P 𝔫 d₂ cl := by
  dsimp only [D_cl, d_cl]; ring

lemma D_cl_mul_W0 (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    D_cl P 𝔫 d_glob cl * W0_val F = d_glob * W_tot P 𝔫 := by
  dsimp only [D_cl, W_tot]; rw [extIndexInOne_mul_d_cl]; ring

/-- Wrapped `O_glob`-lattice component `O_glob ⊗[O_ext] LExtSec` (avoids `Algebra` diamonds). -/
structure LComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : Type where
  val :
    letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
    O_glob P 𝔫 ⊗[O_ext (ep_fn P 𝔫 cl)] LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)

@[ext] lemma LComp.ext {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {d_glob : ℕ}
    {cl : NarrowClassGroup F} {x y : LComp P 𝔫 d_glob cl} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instZeroLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : Zero (LComp P 𝔫 d_glob cl) := ⟨⟨0⟩⟩

instance instAddLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : Add (LComp P 𝔫 d_glob cl) :=
  ⟨fun x y ↦ ⟨letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra;
    x.val + y.val⟩⟩

instance instNegLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : Neg (LComp P 𝔫 d_glob cl) :=
  ⟨fun x ↦ ⟨letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra;
    -x.val⟩⟩

instance instSubLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : Sub (LComp P 𝔫 d_glob cl) :=
  ⟨fun x y ↦ ⟨letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra;
    x.val - y.val⟩⟩

instance instSMulNatLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : SMul ℕ (LComp P 𝔫 d_glob cl) :=
  ⟨fun n x ↦ ⟨letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra;
    n • x.val⟩⟩

instance instSMulIntLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : SMul ℤ (LComp P 𝔫 d_glob cl) :=
  ⟨fun n x ↦ ⟨letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra;
    n • x.val⟩⟩

instance instAddCommGroupLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : AddCommGroup (LComp P 𝔫 d_glob cl) :=
  letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  Function.Injective.addCommGroup LComp.val (fun _ _ h ↦ LComp.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : Module (O_glob P 𝔫) (LComp P 𝔫 d_glob cl) :=
  letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  { smul c x := ⟨c • x.val⟩
    one_smul x := LComp.ext (one_smul (O_glob P 𝔫) x.val)
    mul_smul a b x := LComp.ext (mul_smul a b x.val)
    smul_zero a := LComp.ext (smul_zero a)
    smul_add a x y := LComp.ext (smul_add a x.val y.val)
    add_smul a b x := LComp.ext (add_smul a b x.val)
    zero_smul x := LComp.ext (zero_smul (O_glob P 𝔫) x.val) }

/-- Global `O_glob`-lattice across all narrow class components. -/
abbrev LFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) : Type :=
  Π cl : NarrowClassGroup F, LComp P 𝔫 d_glob cl

/-- Pure tensor constructor into `LComp`. -/
def mkLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (o : O_glob P 𝔫)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) : LComp P 𝔫 d_glob cl :=
  letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  ⟨o ⊗ₜ[O_ext (ep_fn P 𝔫 cl)] s⟩

lemma mkLComp_smul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (c o : O_glob P 𝔫)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) :
    c • mkLComp P 𝔫 d_glob cl o s = mkLComp P 𝔫 d_glob cl (c * o) s := rfl

lemma LComp.inductionOn {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {d_glob : ℕ}
    {cl : NarrowClassGroup F} {motive : LComp P 𝔫 d_glob cl → Prop} (x : LComp P 𝔫 d_glob cl)
    (tmul : ∀ (o : O_glob P 𝔫) (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)),
      motive (mkLComp P 𝔫 d_glob cl o s))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  let : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  rcases x with ⟨v⟩
  induction v using TensorProduct.inductionOn with
  | tmul o s => exact tmul o s
  | add x₁ x₂ hx₁ hx₂ => exact add ⟨x₁⟩ ⟨x₂⟩ hx₁ hx₂

/-- Componentwise `Gal(K_glob/ℚ)`-action on `LComp`. -/
def galLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (σ : Gal(K_glob P 𝔫/ℚ)) :
    LComp P 𝔫 d_glob cl →+ LComp P 𝔫 d_glob cl :=
  letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  letI : Module (O_ext (ep_fn P 𝔫 cl)) (LComp P 𝔫 d_glob cl) :=
    Module.compHom (LComp P 𝔫 d_glob cl)
      ((jO P 𝔫 cl).comp (ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ)).toRingHom)
  let bil : O_glob P 𝔫 →ₗ[O_ext (ep_fn P 𝔫 cl)]
      (LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) →ₗ[O_ext (ep_fn P 𝔫 cl)] LComp P 𝔫 d_glob cl) :=
    { toFun o :=
        { toFun s := mkLComp P 𝔫 d_glob cl (ringOfIntegersAlgEquiv σ o)
            (galLExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (resGal P 𝔫 cl σ) s)
          map_add' s₁ s₂ := LComp.ext <| by
            change _ ⊗ₜ[O_ext _] _ = _ ⊗ₜ[O_ext _] _ + _ ⊗ₜ[O_ext _] _
            rw [map_add, TensorProduct.tmul_add]
          map_smul' a s := LComp.ext <| by
            dsimp only [mkLComp]
            rw [galLExtSec_smul, ← TensorProduct.smul_tmul]
            exact (TensorProduct.smul_tmul'
              (jO P 𝔫 cl (ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ) a))
              (ringOfIntegersAlgEquiv σ o)
              (galLExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (resGal P 𝔫 cl σ) s)).symm }
      map_add' o₁ o₂ := LinearMap.ext fun s ↦ LComp.ext <| by
        change (_ ⊗ₜ[O_ext _] _) = (_ ⊗ₜ[O_ext _] _) + (_ ⊗ₜ[O_ext _] _)
        rw [map_add, TensorProduct.add_tmul]
      map_smul' a o := LinearMap.ext fun s ↦ LComp.ext <| by
        change (ringOfIntegersAlgEquiv σ (jO P 𝔫 cl a * o)) ⊗ₜ[O_ext _] _ =
          (jO P 𝔫 cl (ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ) a)) • (_ ⊗ₜ[O_ext _] _)
        rw [map_mul, ← jO_resGal, ← smul_eq_mul, ← TensorProduct.smul_tmul'] }
  (TensorProduct.lift bil).toAddMonoidHom.comp
    { toFun x := x.val
      map_zero' := rfl
      map_add' _ _ := rfl }

lemma galLComp_mk (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (σ : Gal(K_glob P 𝔫/ℚ)) (o : O_glob P 𝔫)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) :
    galLComp P 𝔫 d_glob cl σ (mkLComp P 𝔫 d_glob cl o s) =
      mkLComp P 𝔫 d_glob cl (ringOfIntegersAlgEquiv σ o)
        (galLExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (resGal P 𝔫 cl σ) s) := rfl

lemma galLComp_smul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (σ : Gal(K_glob P 𝔫/ℚ)) (c : O_glob P 𝔫)
    (x : LComp P 𝔫 d_glob cl) :
    galLComp P 𝔫 d_glob cl σ (c • x) =
      ringOfIntegersAlgEquiv σ c • galLComp P 𝔫 d_glob cl σ x := by
  induction x using LComp.inductionOn with
  | tmul o s =>
    rw [mkLComp_smul, galLComp_mk, galLComp_mk, mkLComp_smul, map_mul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- Global `Gal(K_glob/ℚ)`-action on `LFull`. -/
def galLFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) : LFull P 𝔫 d_glob →+ LFull P 𝔫 d_glob where
  toFun l cl := galLComp P 𝔫 d_glob cl σ (l cl)
  map_zero' := funext fun _ ↦ (galLComp P 𝔫 d_glob _ σ).map_zero
  map_add' _ _ := funext fun _ ↦ (galLComp P 𝔫 d_glob _ σ).map_add _ _

lemma galLFull_smul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (c : O_glob P 𝔫) (l : LFull P 𝔫 d_glob) :
    galLFull P 𝔫 d_glob σ (c • l) = ringOfIntegersAlgEquiv σ c • galLFull P 𝔫 d_glob σ l :=
  funext fun cl ↦ galLComp_smul P 𝔫 d_glob cl σ c (l cl)

private lemma coeff_constHom_mul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom r * f).coeff ν = r * f.coeff ν := by
  have hmem : (PosSupport.zero M, ν) ∈ posPairs M ν := FormalQSeries.mem_posPairs.mpr (zero_add _)
  change (∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2) =
    r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun p hp hne ↦ by
    split_ifs with h0
    · exfalso; apply hne; refine Prod.ext h0 (Subtype.ext ?_)
      have hp' := FormalQSeries.mem_posPairs.mp hp
      have h0' : p.1.1 = 0 := congrArg Subtype.val h0
      change p.2.1 = ν.1; rw [h0', zero_add] at hp'; exact hp'
    · exact zero_mul _) (fun h ↦ absurd hmem h)]; simp

private lemma coeff_smul_O_glob {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (c : O_glob P 𝔫) (f : FormalQSeries F (P.t cl) (K_glob P 𝔫))
    (ν : PosSupport (P.t cl)) :
    (c • f).coeff ν = (c : K_glob P 𝔫) * f.coeff ν := by
  rw [← algebraMap_smul (K_glob P 𝔫) c f, Algebra.smul_def]
  exact coeff_constHom_mul (algebraMap (O_glob P 𝔫) (K_glob P 𝔫) c) f ν

/-- Componentwise formal `q`-expansion on `LComp` into `FormalQSeries F (P.t cl) (K_glob P 𝔫)`. -/
def qLComp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    LComp P 𝔫 d_glob cl →ₗ[O_glob P 𝔫] FormalQSeries F (P.t cl) (K_glob P 𝔫) :=
  letI : Algebra (O_ext (ep_fn P 𝔫 cl)) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let nf : K_glob P 𝔫 := (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl : K_glob P 𝔫)
  let qC (s : LExtSec ep D) (ν : PosSupport (P.t cl)) : O_ext ep :=
    (qOExt ep D s.val).1.coeff ⟨ν.1, polarization_le_rmExtQLattice ep ν.2.1, ν.2.2⟩
  let toFun0 (o : O_glob P 𝔫) (s : LExtSec ep D) : FormalQSeries F (P.t cl) (K_glob P 𝔫) :=
    ⟨fun ν ↦ nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl (qC s ν : K_ext ep))⟩
  letI : Module (O_ext ep) (FormalQSeries F (P.t cl) (K_glob P 𝔫)) :=
    Module.compHom (FormalQSeries F (P.t cl) (K_glob P 𝔫))
      ((algebraMap (O_glob P 𝔫) (K_glob P 𝔫)).comp (jO P 𝔫 cl))
  let bil : O_glob P 𝔫 →ₗ[O_ext ep]
      (LExtSec ep D →ₗ[O_ext ep] FormalQSeries F (P.t cl) (K_glob P 𝔫)) :=
    { toFun o :=
        { toFun s := toFun0 o s
          map_add' s₁ s₂ := by
            ext ν
            change nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl ((qC (s₁ + s₂) ν : O_ext ep) : K_ext ep)) =
              nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl ((qC s₁ ν : O_ext ep) : K_ext ep)) +
              nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl ((qC s₂ ν : O_ext ep) : K_ext ep))
            have ha : qC (s₁ + s₂) ν = qC s₁ ν + qC s₂ ν := by
              change ((qLExtSec ep D (s₁ + s₂)).1.coeff _ : O_ext ep) = _
              rw [map_add]; rfl
            rw [ha]; push_cast; rw [map_add]; ring
          map_smul' a s := by
            have hs (ν : PosSupport (P.t cl)) : qC (a • s) ν = a * qC s ν := by
              have h := congrArg (fun u : Q0_ext ep ↦
                  u.1.coeff ⟨ν.1, polarization_le_rmExtQLattice ep ν.2.1, ν.2.2⟩)
                ((qLExtSec ep D).map_smul a s)
              change qC (a • s) ν =
                (FormalQSeries.constHom a * (qLExtSec ep D s).1).coeff
                  ⟨ν.1, polarization_le_rmExtQLattice ep ν.2.1, ν.2.2⟩ at h
              rw [h, coeff_constHom_mul]; rfl
            ext ν
            change nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl ((qC (a • s) ν : O_ext ep) : K_ext ep)) =
              (FormalQSeries.constHom ((jO P 𝔫 cl a : O_glob P 𝔫) : K_glob P 𝔫) *
                toFun0 o s).coeff ν
            rw [coeff_constHom_mul, hs ν]
            change nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl ((a * qC s ν : O_ext ep) : K_ext ep)) =
              ((jO P 𝔫 cl a : O_glob P 𝔫) : K_glob P 𝔫) *
                (nf * ((o : K_glob P 𝔫) * jK P 𝔫 cl ((qC s ν : O_ext ep) : K_ext ep)))
            push_cast; rw [map_mul, ← jO_coe]; ring }
      map_add' o₁ o₂ := LinearMap.ext fun s ↦ by
        ext ν; change nf * (((o₁ + o₂ : O_glob P 𝔫) : K_glob P 𝔫) * _) =
          nf * ((o₁ : K_glob P 𝔫) * _) + nf * ((o₂ : K_glob P 𝔫) * _)
        push_cast; ring
      map_smul' a o := LinearMap.ext fun s ↦ by
        ext ν
        change nf * ((((jO P 𝔫 cl a * o : O_glob P 𝔫) : K_glob P 𝔫)) * _) =
          (FormalQSeries.constHom ((jO P 𝔫 cl a : O_glob P 𝔫) : K_glob P 𝔫) *
            toFun0 o s).coeff ν
        rw [coeff_constHom_mul]; push_cast; dsimp only [toFun0]; ring }
  { toFun x := TensorProduct.lift bil x.val
    map_add' x y := (TensorProduct.lift bil).map_add x.val y.val
    map_smul' c x := by
      induction x using LComp.inductionOn with
      | tmul o s =>
        rw [mkLComp_smul]
        change TensorProduct.lift bil ((c * o) ⊗ₜ[O_ext _] s) =
          c • TensorProduct.lift bil (o ⊗ₜ[O_ext _] s)
        simp only [TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk]
        ext ν
        rw [coeff_smul_O_glob]
        change nf * (((c * o : O_glob P 𝔫) : K_glob P 𝔫) * _) =
          (c : K_glob P 𝔫) * (nf * ((o : K_glob P 𝔫) * _))
        push_cast; ring
      | add x y hx hy =>
        have hval : (c • (x + y)).val = c • x.val + c • y.val := by
          change c • (x.val + y.val) = _; exact smul_add c x.val y.val
        change (TensorProduct.lift bil) (c • (x + y)).val =
          (RingHom.id (O_glob P 𝔫)) c • (TensorProduct.lift bil) (x + y).val
        have hadd : (x + y).val = x.val + y.val := rfl
        have hx' : (TensorProduct.lift bil) (c • x.val) = c • (TensorProduct.lift bil) x.val := hx
        have hy' : (TensorProduct.lift bil) (c • y.val) = c • (TensorProduct.lift bil) y.val := hy
        rw [hval, hadd, map_add, map_add, hx', hy', ← smul_add]; rfl }

lemma qLComp_mk (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (o : O_glob P 𝔫)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) (ν : PosSupport (P.t cl)) :
    (qLComp P 𝔫 d_glob cl (mkLComp P 𝔫 d_glob cl o s)).coeff ν =
      (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl : K_glob P 𝔫) *
        ((o : K_glob P 𝔫) * jK P 𝔫 cl
          (((qOExt (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) s.val).1.coeff
            ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩ : O_ext _) : K_ext _)) := rfl

lemma qLComp_gal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (σ : Gal(K_glob P 𝔫/ℚ)) (x : LComp P 𝔫 d_glob cl) :
    qLComp P 𝔫 d_glob cl (galLComp P 𝔫 d_glob cl σ x) =
      TateCuspData.mapFormalQSeries σ.toRingHom (qLComp P 𝔫 d_glob cl x) := by
  induction x using LComp.inductionOn with
  | tmul o s =>
    ext ν
    change (qLComp P 𝔫 d_glob cl (galLComp P 𝔫 d_glob cl σ (mkLComp P 𝔫 d_glob cl o s))).coeff ν =
      σ ((qLComp P 𝔫 d_glob cl (mkLComp P 𝔫 d_glob cl o s)).coeff ν)
    rw [galLComp_mk, qLComp_mk, qLComp_mk]
    have hnf : σ (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl : K_glob P 𝔫) =
        (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl : K_glob P 𝔫) := by
      rw [← eq_ratCast (algebraMap ℚ (K_glob P 𝔫)), AlgEquiv.commutes]
    have hq := congrArg (fun u : Q0_ext (ep_fn P 𝔫 cl) ↦ u.1.coeff
      ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩)
      (qLExtSec_gal (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (resGal P 𝔫 cl σ) s)
    have hq' : ((qOExt (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)
          (galLExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (resGal P 𝔫 cl σ) s).val).1.coeff
          ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩ : O_ext _) =
        ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ)
          ((qOExt (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) s.val).1.coeff
            ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩) := hq
    rw [map_mul, map_mul, hnf, hq']
    have hj := jK_resGal P 𝔫 cl σ
      ((qOExt (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) s.val).1.coeff
        ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩ : O_ext _)
    change _ = _ * (σ (o : K_glob P 𝔫) * _)
    change ↑(normFactor_rat P (↑(d_glob * W_tot P 𝔫)) cl) *
        (σ (o : K_glob P 𝔫) * jK P 𝔫 cl (resGal P 𝔫 cl σ _)) = _
    rw [hj]
  | add x y hx hy =>
    rw [map_add (galLComp P 𝔫 d_glob cl σ), map_add (qLComp P 𝔫 d_glob cl), hx, hy,
      map_add (qLComp P 𝔫 d_glob cl)]
    ext ν
    change σ ((qLComp P 𝔫 d_glob cl x).coeff ν) + σ ((qLComp P 𝔫 d_glob cl y).coeff ν) =
      σ ((qLComp P 𝔫 d_glob cl x).coeff ν + (qLComp P 𝔫 d_glob cl y).coeff ν)
    exact (map_add σ _ _).symm

/-- Global `QExpansion F (K_glob P 𝔫)` map on `LFull`. -/
def qLFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    LFull P 𝔫 d_glob →ₗ[O_glob P 𝔫] QExpansion F (K_glob P 𝔫) where
  toFun l :=
    (fun 𝔪 ↦ let c := posGeneratorClass 𝔪
      let b := posGenerator P 𝔪
      have hb : b ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
        FractionalIdeal.spanSingleton_le_iff_mem.mp <| by
          rw [(posGenerator_spec P 𝔪).2]
          simpa using mul_le_mul_of_nonneg_right
            (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦
              FractionalIdeal.coeIdeal_le_one hx) zero_le
      (qLComp P 𝔫 d_glob c (l c)).coeff ⟨b, hb, Or.inr (posGenerator_spec P 𝔪).1⟩,
     fun cl ↦ (qLComp P 𝔫 d_glob cl (l cl)).coeff (PosSupport.zero (P.t cl)))
  map_add' l₁ l₂ := Prod.ext
    (funext fun 𝔪 ↦ by
      change ((qLComp P 𝔫 d_glob (posGeneratorClass 𝔪) (l₁ _ + l₂ _)).coeff _) = _
      rw [map_add]; rfl)
    (funext fun cl ↦ by
      change ((qLComp P 𝔫 d_glob cl (l₁ cl + l₂ cl)).coeff _) = _
      rw [map_add]; rfl)
  map_smul' c l := Prod.ext
    (funext fun 𝔪 ↦ by
      change ((qLComp P 𝔫 d_glob (posGeneratorClass 𝔪) (c • l _)).coeff _) =
        (c : K_glob P 𝔫) * _
      rw [map_smul, coeff_smul_O_glob])
    (funext fun cl ↦ by
      change ((qLComp P 𝔫 d_glob cl (c • l cl)).coeff _) = (c : K_glob P 𝔫) * _
      rw [map_smul, coeff_smul_O_glob])

lemma qLFull_gal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) (l : LFull P 𝔫 d_glob) :
    qLFull P 𝔫 d_glob (galLFull P 𝔫 d_glob σ l) =
      QExpansion.map σ.toRingHom (qLFull P 𝔫 d_glob l) :=
  Prod.ext
    (funext fun _ ↦ by
      dsimp only [qLFull, QExpansion.map, galLFull]
      simp [qLComp_gal]; rfl)
    (funext fun _ ↦ by
      dsimp only [qLFull, QExpansion.map, galLFull]
      simp [qLComp_gal]; rfl)

end GlobalLatticeAndActions

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
