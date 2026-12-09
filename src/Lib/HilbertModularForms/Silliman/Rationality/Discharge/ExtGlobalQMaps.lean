module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalEval
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalMul
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtQExpPeriod
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Global `q`-Expansion Maps and Cancellation Lemmas (`ExtGlobalQMaps`)

1. `qLComp_K`, `qLComp_ℂ`, `qLFull_K`, `qLFull_ℂ`.
2. `q_compCancel`, `qLComp_ℂ_eq_normFactor_mul`, `compAnRight_tmul`: bridges between
   `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp)` and `ℂ ⊗[O_ext] LExtSec`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GlobalQExpMaps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma coeff_smul_ring {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (r • f).coeff ν = r * f.coeff ν := by
  rw [Algebra.smul_def]
  have hmem : (PosSupport.zero M, ν) ∈ posPairs M ν := FormalQSeries.mem_posPairs.mpr (zero_add _)
  change (∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2) = r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun p hp hne ↦ by
    split_ifs with h0
    · exfalso; apply hne; refine Prod.ext h0 (Subtype.ext ?_)
      have hp' : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
      have h0' : p.1.1 = 0 := congrArg Subtype.val h0
      change p.2.1 = ν.1; rw [h0', zero_add] at hp'; exact hp'
    · exact zero_mul _) (fun h ↦ absurd hmem h)]; simp

private lemma coeff_smul_O_glob' {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (o : O_glob P 𝔫) (f : FormalQSeries F (P.t cl) (K_glob P 𝔫))
    (ν : PosSupport (P.t cl)) :
    (o • f).coeff ν = (o : K_glob P 𝔫) * f.coeff ν := by
  rw [← algebraMap_smul (K_glob P 𝔫) o f]; exact coeff_smul_ring _ f ν

/-- `K_glob`-linear `q`-expansion on `K_glob ⊗[O_glob] LComp cl`. -/
def qLComp_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl) →ₗ[K_glob P 𝔫]
      FormalQSeries F (P.t cl) (K_glob P 𝔫) :=
  let bil : K_glob P 𝔫 →ₗ[O_glob P 𝔫]
      (LComp P 𝔫 d_glob cl →ₗ[O_glob P 𝔫] FormalQSeries F (P.t cl) (K_glob P 𝔫)) :=
    { toFun k :=
        { toFun x := k • qLComp P 𝔫 d_glob cl x
          map_add' x y := by rw [map_add, smul_add]
          map_smul' o x := by
            rw [map_smul]; ext ν
            rw [coeff_smul_ring, coeff_smul_O_glob', coeff_smul_O_glob', coeff_smul_ring]
            simp only [RingHom.id_apply]; ring }
      map_add' k₁ k₂ := LinearMap.ext fun x ↦ by simp [add_smul]
      map_smul' o k := LinearMap.ext fun x ↦ by
        ext ν
        change (((o : K_glob P 𝔫) * k) • qLComp P 𝔫 d_glob cl x).coeff ν =
          (o • (k • qLComp P 𝔫 d_glob cl x)).coeff ν
        rw [coeff_smul_ring, coeff_smul_O_glob', coeff_smul_ring]; ring }
  let raw := TensorProduct.lift bil
  { toFun := raw
    map_add' := raw.map_add
    map_smul' k y := by
      induction y using TensorProduct.inductionOn with
      | tmul k' x =>
        change raw ((k * k') ⊗ₜ[O_glob P 𝔫] x) = k • raw (k' ⊗ₜ[O_glob P 𝔫] x)
        simp only [raw, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      | add y₁ y₂ hy₁ hy₂ => rw [smul_add, map_add, map_add, hy₁, hy₂, smul_add] }

lemma qLComp_K_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (k : K_glob P 𝔫) (x : LComp P 𝔫 d_glob cl)
    (ν : PosSupport (P.t cl)) :
    (qLComp_K P 𝔫 d_glob cl (k ⊗ₜ[O_glob P 𝔫] x)).coeff ν =
      k * (qLComp P 𝔫 d_glob cl x).coeff ν := by
  dsimp only [qLComp_K]; rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
  exact coeff_smul_ring k _ ν

/-- `ℂ`-linear `q`-expansion on `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LComp cl)`. -/
def qLComp_ℂ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)) →ₗ[ℂ]
      FormalQSeries F (P.t cl) ℂ :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  letI : Module (K_glob P 𝔫) (FormalQSeries F (P.t cl) ℂ) :=
    Module.compHom (FormalQSeries F (P.t cl) ℂ) (ιK_glob P 𝔫)
  let bil : ℂ →ₗ[K_glob P 𝔫]
      ((K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl) →ₗ[K_glob P 𝔫] FormalQSeries F (P.t cl) ℂ) :=
    { toFun c :=
        { toFun y := c • TateCuspData.mapFormalQSeries (ιK_glob P 𝔫) (qLComp_K P 𝔫 d_glob cl y)
          map_add' y₁ y₂ := by rw [map_add, map_add, smul_add]
          map_smul' k y := by
            rw [map_smul]; ext ν
            change (c • TateCuspData.mapFormalQSeries (ιK_glob P 𝔫)
              (k • qLComp_K P 𝔫 d_glob cl y)).coeff ν =
              (ιK_glob P 𝔫 k • (c • TateCuspData.mapFormalQSeries (ιK_glob P 𝔫)
                (qLComp_K P 𝔫 d_glob cl y))).coeff ν
            rw [coeff_smul_ring, coeff_smul_ring, coeff_smul_ring]
            change c * ιK_glob P 𝔫 ((k • qLComp_K P 𝔫 d_glob cl y).coeff ν) =
              ιK_glob P 𝔫 k * (c * ιK_glob P 𝔫 ((qLComp_K P 𝔫 d_glob cl y).coeff ν))
            rw [coeff_smul_ring, map_mul]; ring }
      map_add' c₁ c₂ := LinearMap.ext fun y ↦ by simp [add_smul]
      map_smul' k c := LinearMap.ext fun y ↦ by
        let G := TateCuspData.mapFormalQSeries (ιK_glob P 𝔫) (qLComp_K P 𝔫 d_glob cl y)
        ext ν; change ((ιK_glob P 𝔫 k * c) • G).coeff ν = (ιK_glob P 𝔫 k • (c • G)).coeff ν
        rw [coeff_smul_ring, coeff_smul_ring, coeff_smul_ring]
        change (ιK_glob P 𝔫 k * c) * G.coeff ν = ιK_glob P 𝔫 k * (c * G.coeff ν); ring }
  let raw := TensorProduct.lift bil
  { toFun := raw
    map_add' := raw.map_add
    map_smul' c z := by
      induction z using TensorProduct.inductionOn with
      | tmul c' y =>
        change raw ((c * c') ⊗ₜ[K_glob P 𝔫] y) = c • raw (c' ⊗ₜ[K_glob P 𝔫] y)
        simp only [raw, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, map_add, hz₁, hz₂, smul_add] }

lemma qLComp_ℂ_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) (c : ℂ) (y : K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl)
    (ν : PosSupport (P.t cl)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (qLComp_ℂ P 𝔫 d_glob cl (c ⊗ₜ[K_glob P 𝔫] y)).coeff ν =
      c * ιK_glob P 𝔫 ((qLComp_K P 𝔫 d_glob cl y).coeff ν) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Module (K_glob P 𝔫) (FormalQSeries F (P.t cl) ℂ) := Module.compHom _ (ιK_glob P 𝔫)
  dsimp only [qLComp_ℂ]; rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
  exact coeff_smul_ring c _ ν

/-- `K_glob`-linear DK `q`-expansion on `K_glob ⊗[O_glob] LFull`. -/
def qLFull_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob) →ₗ[K_glob P 𝔫] QExpansion F (K_glob P 𝔫) :=
  let bil : K_glob P 𝔫 →ₗ[O_glob P 𝔫]
      (LFull P 𝔫 d_glob →ₗ[O_glob P 𝔫] QExpansion F (K_glob P 𝔫)) :=
    { toFun k :=
        { toFun l := k • qLFull P 𝔫 d_glob l
          map_add' l₁ l₂ := by rw [map_add, smul_add]
          map_smul' o l := by
            rw [map_smul]; ext <;>
              · change k * ((o : K_glob P 𝔫) * _) = (o : K_glob P 𝔫) * (k * _)
                ring }
      map_add' k₁ k₂ := LinearMap.ext fun l ↦ by simp [add_smul]
      map_smul' o k := LinearMap.ext fun l ↦ by
        change ((o : K_glob P 𝔫) * k) • qLFull P 𝔫 d_glob l =
          (o : K_glob P 𝔫) • (k • qLFull P 𝔫 d_glob l)
        rw [mul_smul] }
  let raw := TensorProduct.lift bil
  { toFun := raw
    map_add' := raw.map_add
    map_smul' k m := by
      induction m using TensorProduct.inductionOn with
      | tmul k' l =>
        change raw ((k * k') ⊗ₜ[O_glob P 𝔫] l) = k • raw (k' ⊗ₜ[O_glob P 𝔫] l)
        simp only [raw, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      | add m₁ m₂ hm₁ hm₂ => rw [smul_add, map_add, map_add, hm₁, hm₂, smul_add] }

lemma qLFull_K_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (k : K_glob P 𝔫) (l : LFull P 𝔫 d_glob) :
    qLFull_K P 𝔫 d_glob (k ⊗ₜ[O_glob P 𝔫] l) = k • qLFull P 𝔫 d_glob l := by
  dsimp only [qLFull_K]; rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]; rfl

/-- `ℂ`-linear DK `q`-expansion on `ℂ ⊗[K_glob] (K_glob ⊗[O_glob] LFull)`. -/
def qLFull_ℂ (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob)) →ₗ[ℂ] QExpansion F ℂ :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  letI : Module (K_glob P 𝔫) (QExpansion F ℂ) :=
    Module.compHom (QExpansion F ℂ) (ιK_glob P 𝔫)
  let bil : ℂ →ₗ[K_glob P 𝔫]
      ((K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob) →ₗ[K_glob P 𝔫] QExpansion F ℂ) :=
    { toFun c :=
        { toFun m := c • QExpansion.map (ιK_glob P 𝔫) (qLFull_K P 𝔫 d_glob m)
          map_add' m₁ m₂ := by rw [map_add, map_add, smul_add]
          map_smul' k m := by
            rw [map_smul]; ext x
            · change c * ιK_glob P 𝔫 ((k • qLFull_K P 𝔫 d_glob m).1 x) =
                ιK_glob P 𝔫 k * (c * ιK_glob P 𝔫 ((qLFull_K P 𝔫 d_glob m).1 x))
              change c * ιK_glob P 𝔫 (k * (qLFull_K P 𝔫 d_glob m).1 x) = _
              rw [map_mul]; ring
            · change c * ιK_glob P 𝔫 ((k • qLFull_K P 𝔫 d_glob m).2 x) =
                ιK_glob P 𝔫 k * (c * ιK_glob P 𝔫 ((qLFull_K P 𝔫 d_glob m).2 x))
              change c * ιK_glob P 𝔫 (k * (qLFull_K P 𝔫 d_glob m).2 x) = _
              rw [map_mul]; ring }
      map_add' c₁ c₂ := LinearMap.ext fun m ↦ by ext <;> simp [add_smul]
      map_smul' k c := LinearMap.ext fun m ↦ by
        let G := QExpansion.map (ιK_glob P 𝔫) (qLFull_K P 𝔫 d_glob m)
        change (ιK_glob P 𝔫 k * c) • G = ιK_glob P 𝔫 k • (c • G); rw [mul_smul] }
  let raw := TensorProduct.lift bil
  { toFun := raw
    map_add' := raw.map_add
    map_smul' c z := by
      induction z using TensorProduct.inductionOn with
      | tmul c' m =>
        change raw ((c * c') ⊗ₜ[K_glob P 𝔫] m) = c • raw (c' ⊗ₜ[K_glob P 𝔫] m)
        simp only [raw, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, map_add, hz₁, hz₂, smul_add] }

lemma qLFull_ℂ_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (c : ℂ) (m : K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    qLFull_ℂ P 𝔫 d_glob (c ⊗ₜ[K_glob P 𝔫] m) =
      c • QExpansion.map (ιK_glob P 𝔫) (qLFull_K P 𝔫 d_glob m) := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Module (K_glob P 𝔫) (QExpansion F ℂ) := Module.compHom (QExpansion F ℂ) (ιK_glob P 𝔫)
  dsimp only [qLFull_ℂ]; rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]; rfl

end GlobalQExpMaps

section CancelBridges

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Formal `q`-series map on `ℂ ⊗[O_ext ep] LExtSec ep D`. -/
def q_compCancel {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (D : ℕ) :
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    (ℂ ⊗[O_ext ep] LExtSec ep D) →ₗ[ℂ] FormalQSeries F (rmExtQLattice ep) ℂ :=
  letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  letI : Module (O_ext ep) (FormalQSeries F (rmExtQLattice ep) ℂ) :=
    Module.compHom (FormalQSeries F (rmExtQLattice ep) ℂ) (ιO_ext ep)
  let bil : ℂ →ₗ[O_ext ep] (LExtSec ep D →ₗ[O_ext ep] FormalQSeries F (rmExtQLattice ep) ℂ) :=
    { toFun c :=
        { toFun s := c • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D s.val).1
          map_add' s₁ s₂ := by
            have ha : qOExt ep D (s₁ + s₂).val = qOExt ep D s₁.val + qOExt ep D s₂.val :=
              (qLExtSec ep D).map_add s₁ s₂
            rw [ha]; change c • TateCuspData.mapFormalQSeries (ιO_ext ep)
              ((qOExt ep D s₁.val).1 + (qOExt ep D s₂.val).1) = _
            rw [map_add, smul_add]
          map_smul' o s := by
            have hs : qOExt ep D (o • s).val = o • qOExt ep D s.val :=
              (qLExtSec ep D).map_smul o s
            rw [hs]; ext ν
            have h1 : (TateCuspData.mapFormalQSeries (ιO_ext ep)
                (o • qOExt ep D s.val).1).coeff ν =
                ιO_ext ep o * ιO_ext ep ((qOExt ep D s.val).1.coeff ν) := by
              change ιO_ext ep ((o • (qOExt ep D s.val).1).coeff ν) = _
              rw [coeff_smul_ring, map_mul]
            simp only [RingHom.id_apply]
            change (c • TateCuspData.mapFormalQSeries (ιO_ext ep) (o • qOExt ep D s.val).1).coeff ν =
              (ιO_ext ep o • (c • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D s.val).1)).coeff ν
            rw [coeff_smul_ring, coeff_smul_ring, coeff_smul_ring]
            change c * (TateCuspData.mapFormalQSeries (ιO_ext ep) (o • qOExt ep D s.val).1).coeff ν =
              ιO_ext ep o * (c * ιO_ext ep ((qOExt ep D s.val).1.coeff ν))
            rw [h1]; ring }
      map_add' c₁ c₂ := LinearMap.ext fun s ↦ by simp [add_smul]
      map_smul' o c := LinearMap.ext fun s ↦ by
        simp only [RingHom.id_apply]
        let G := TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D s.val).1
        change (ιO_ext ep o * c) • G = ιO_ext ep o • (c • G); rw [mul_smul] }
  let raw := TensorProduct.lift bil
  { toFun := raw
    map_add' := raw.map_add
    map_smul' c z := by
      induction z using TensorProduct.inductionOn with
      | tmul c' s =>
        change raw ((c * c') ⊗ₜ[O_ext ep] s) = c • raw (c' ⊗ₜ[O_ext ep] s)
        simp only [raw, TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, mul_smul]
      | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, map_add, hz₁, hz₂, smul_add] }

lemma q_compCancel_tmul {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (D : ℕ) (c : ℂ) (s : LExtSec ep D) :
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    q_compCancel ep D (c ⊗ₜ[O_ext ep] s) =
      c • TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D s.val).1 := by
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  let : Module (O_ext ep) (FormalQSeries F (rmExtQLattice ep) ℂ) :=
    Module.compHom (FormalQSeries F (rmExtQLattice ep) ℂ) (ιO_ext ep)
  dsimp only [q_compCancel]; rw [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]; rfl

private lemma qLComp_ℂ_eq_normFactor_mul_tmul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (d_glob : ℕ) (cl : NarrowClassGroup F) (c : ℂ) (k : K_glob P 𝔫) (o : O_glob P 𝔫)
    (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) (ν : PosSupport (P.t cl)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    (qLComp_ℂ P 𝔫 d_glob cl (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s))).coeff ν =
      normFactor P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl *
        (q_compCancel (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)
          (compCancelLeft P 𝔫 d_glob cl
            (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s)))).coeff
            ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩ := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_glob P 𝔫) ℂ := (ιO_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  have : IsScalarTower (O_glob P 𝔫) (K_glob P 𝔫) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (O_ext ep) (O_glob P 𝔫) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιO_glob_comp_jO P 𝔫 cl |> RingHom.congr_fun <| x).symm
  have hcomp : compCancelLeft P 𝔫 d_glob cl
      (c ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s)) =
      (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) ⊗ₜ[O_ext ep] s := by
    dsimp only [compCancelLeft, LinearEquiv.trans_apply]
    rw [AlgebraTensorModule.cancelBaseChange_tmul]
    change (AlgebraTensorModule.cancelBaseChange (O_ext ep) (O_glob P 𝔫) ℂ ℂ (LExtSec ep D))
      ((k • c) ⊗ₜ[O_glob P 𝔫] (o ⊗ₜ[O_ext ep] s)) = _
    rw [AlgebraTensorModule.cancelBaseChange_tmul]
    change (ιO_glob P 𝔫 o • (ιK_glob P 𝔫 k • c)) ⊗ₜ[O_ext ep] s = _
    rw [smul_eq_mul, smul_eq_mul]; congr 1; ring
  rw [hcomp, q_compCancel_tmul, qLComp_ℂ_tmul, qLComp_K_tmul, qLComp_mk, coeff_smul_ring]
  have hnf : (ιK_glob P 𝔫) (normFactor_rat P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl : K_glob P 𝔫) =
      normFactor P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl :=
    (map_ratCast (ιK_glob P 𝔫) _).trans
      (normFactor_rat_eq P ((Int.even_natCast _).mpr ((even_W_tot P 𝔫).mul_left d_glob)) cl)
  have hj : ιK_glob P 𝔫 (jK P 𝔫 cl
      (((qOExt ep D s.val).1.coeff ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩ : O_ext ep) : K_ext ep)) =
      ιO_ext ep ((qOExt ep D s.val).1.coeff ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩) :=
    RingHom.congr_fun (ιK_glob_comp_jK P 𝔫 cl) _
  have ho : ιK_glob P 𝔫 (o : K_glob P 𝔫) = ιO_glob P 𝔫 o := rfl
  rw [map_mul, map_mul, map_mul, hnf, hj, ho]
  change _ = normFactor P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl *
    (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o *
      ιO_ext ep ((qOExt ep D s.val).1.coeff ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩))
  ring

lemma qLComp_ℂ_eq_normFactor_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (d_glob : ℕ) (cl : NarrowClassGroup F)
    (z : letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
      ℂ ⊗[K_glob P 𝔫] (K_glob P 𝔫 ⊗[O_glob P 𝔫] LComp P 𝔫 d_glob cl))
    (ν : PosSupport (P.t cl)) :
    (qLComp_ℂ P 𝔫 d_glob cl z).coeff ν =
      normFactor P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) cl *
        (q_compCancel (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)
          (compCancelLeft P 𝔫 d_glob cl z)).coeff
            ⟨ν.1, polarization_le_rmExtQLattice _ ν.2.1, ν.2.2⟩ := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    induction y using TensorProduct.inductionOn with
    | tmul k x =>
      induction x using LComp.inductionOn with
      | tmul o s => exact qLComp_ℂ_eq_normFactor_mul_tmul P 𝔫 d_glob cl c k o s ν
      | add x₁ x₂ hx₁ hx₂ =>
        rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add]
        exact (congrArg₂ (· + ·) hx₁ hx₂).trans (mul_add _ _ _).symm
    | add y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add]
      exact (congrArg₂ (· + ·) hy₁ hy₂).trans (mul_add _ _ _).symm
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hz₁ hz₂).trans (mul_add _ _ _).symm

lemma compAnRight_tmul (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    (c : ℂ) (s : LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl)) :
    let ep := ep_fn P 𝔫 cl
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    (compAnRight hF P 𝔫 hd cl (c ⊗ₜ[O_ext ep] s)).1 =
      fun τ ↦ c * (anFun_ℂ ep (D_cl_pos P 𝔫 hd cl)
        (extBaseSectionC ep (D_cl P 𝔫 d_glob cl) s.val)).1 τ := by
  let ep := ep_fn P 𝔫 cl
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  have h_eq : compAnRight hF P 𝔫 hd cl (c ⊗ₜ[O_ext ep] s) =
      c • compAnRight hF P 𝔫 hd cl ((1 : ℂ) ⊗ₜ[O_ext ep] s) := by
    rw [← map_smul]; congr 1; rw [TensorProduct.smul_tmul']; simp
  refine (congrArg Subtype.val h_eq).trans ?_
  rw [Submodule.coe_smul, compAnRight_one_tmul]; rfl

end CancelBridges

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
