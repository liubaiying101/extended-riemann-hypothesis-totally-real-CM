module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1AlgConst
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TensorFixedField
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1FunctionField
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Twisted `μ`-Model Function Field `L^μ` — Construction and `Field` Instance (`TwistedFieldDef`)

Builds:
1. `OrbitCompositumRing M 𝔫 c₀ := K(U'_{c₀, muLine}) ⊗[M.KGlob] OrbitEcyc M 𝔫`;
2. `orbitK1ScaleAut` and `orbitDiagGalAct : Gal(OrbitEcyc / M.KGlob) →* Aut(OrbitCompositumRing)`
   acting diagonally as `σ ↦ orbitK1ScaleAut (orbitCycChar σ) ⊗ σ`;
3. `OrbitTwistedField M 𝔫 c₀` (fixed subalgebra wrapper) with its unconditional `Field` instance
   (via `TensorFixedField.isUnit_of_ne_zero_of_forall_congr_eq` and `K1AlgConst`) and complex
   evaluation `orbitTwistedFieldEvalC : L^μ →+* ℂ` at `orbitTwistedTau`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section TwistedFieldDef

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `M.KGlob`-algebra structure on `K(U'_{c₀, T})` via `orbitK1ConstHom`. -/
@[instance_reducible]
def kGlobAlgOrbitK1 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ T).functionField :=
  (orbitK1ConstHom M 𝔫 c₀ T).toAlgebra

/-- Tensor compositum `K(U'_{c₀, muLine}) ⊗[M.KGlob] OrbitEcyc M 𝔫`. -/
abbrev OrbitCompositumRing (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField ⊗[M.KGlob] OrbitEcyc M 𝔫

/-- `M.KGlob`-algebra automorphism of `K(U'_{c₀, muLine})` induced by `orbitK1ScaleAct a`. -/
def orbitK1ScaleAut (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    (ZMod (pPartNorm p 𝔫))ˣ →*
      ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField ≃ₐ[M.KGlob]
        (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  { toFun := fun a ↦
      { toFun := (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom).hom
        invFun := (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a⁻¹).asIso.hom).hom
        left_inv := fun x ↦ by
          change (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom ≫
            dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a⁻¹).asIso.hom) x = x
          rw [← dominantFunctionFieldMap_comp,
            dominantFunctionFieldMap_congr' (show (orbitK1ScaleAct M 𝔫 c₀ a⁻¹).asIso.hom ≫
              (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom = 𝟙 _ by
                change (orbitK1ScaleActOver M 𝔫 c₀ a⁻¹).left ≫
                  (orbitK1ScaleActOver M 𝔫 c₀ a).left = 𝟙 _
                rw [← Over.comp_left, ← orbitK1ScaleActOver_mul, mul_inv_cancel,
                  orbitK1ScaleActOver_one]; rfl),
            dominantFunctionFieldMap_id]; rfl
        right_inv := fun x ↦ by
          change (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a⁻¹).asIso.hom ≫
            dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) x = x
          rw [← dominantFunctionFieldMap_comp,
            dominantFunctionFieldMap_congr' (show (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom ≫
              (orbitK1ScaleAct M 𝔫 c₀ a⁻¹).asIso.hom = 𝟙 _ by
                change (orbitK1ScaleActOver M 𝔫 c₀ a).left ≫
                  (orbitK1ScaleActOver M 𝔫 c₀ a⁻¹).left = 𝟙 _
                rw [← Over.comp_left, ← orbitK1ScaleActOver_mul, inv_mul_cancel,
                  orbitK1ScaleActOver_one]; rfl),
            dominantFunctionFieldMap_id]; rfl
        map_mul' := map_mul _
        map_add' := map_add _
        commutes' := fun k ↦ RingHom.congr_fun (orbitK1ScaleAct_comp_constHom M 𝔫 c₀ a) k }
    map_one' := by
      ext x
      change dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom x = x
      rw [dominantFunctionFieldMap_congr' (show (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ by
        rw [map_one]; rfl), dominantFunctionFieldMap_id]; rfl
    map_mul' := fun a b ↦ by
      ext x
      change dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ (a * b)).asIso.hom x =
        (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ b).asIso.hom ≫
          dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) x
      rw [← dominantFunctionFieldMap_comp,
        dominantFunctionFieldMap_congr' (show (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom ≫
          (orbitK1ScaleAct M 𝔫 c₀ b).asIso.hom =
          (orbitK1ScaleAct M 𝔫 c₀ (a * b)).asIso.hom by
            change (orbitK1ScaleActOver M 𝔫 c₀ a).left ≫
              (orbitK1ScaleActOver M 𝔫 c₀ b).left = (orbitK1ScaleActOver M 𝔫 c₀ (a * b)).left
            rw [← Over.comp_left, ← orbitK1ScaleActOver_mul, mul_comm b a])] }

/-- Diagonal `Gal(OrbitEcyc M 𝔫 / M.KGlob)`-action on `OrbitCompositumRing M 𝔫 c₀`:
`σ ↦ orbitK1ScaleAut (orbitCycChar σ) ⊗ σ`. -/
def orbitDiagGalAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) →*
      (OrbitCompositumRing M 𝔫 c₀ ≃ₐ[M.KGlob] OrbitCompositumRing M 𝔫 c₀) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  { toFun := fun σ ↦
      Algebra.TensorProduct.congr (orbitK1ScaleAut M 𝔫 c₀ (orbitCycChar M 𝔫 σ)) σ
    map_one' := by
      ext z
      induction z using TensorProduct.inductionOn with
      | add x y ihx ihy => rw [map_add, AlgEquiv.one_apply, ihx, ihy]; rfl
      | tmul x y =>
        simp only [Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
          Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.one_apply]; rfl
    map_mul' := fun σ₁ σ₂ ↦ by
      ext z
      induction z using TensorProduct.inductionOn with
      | add x y ihx ihy =>
        rw [map_add, AlgEquiv.mul_apply, map_add, map_add]
        exact congrArg₂ (· + ·) ihx ihy
      | tmul x y =>
        simp only [Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
          Algebra.TensorProduct.map_tmul, map_mul, AlgEquiv.mul_apply]; rfl }

/-- Fixed `M.KGlob`-subalgebra of `OrbitCompositumRing M 𝔫 c₀` under `orbitDiagGalAct`. -/
def orbitTwistedSubalgebra (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    Subalgebra M.KGlob (OrbitCompositumRing M 𝔫 c₀) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  { carrier := {z | ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫, orbitDiagGalAct M 𝔫 c₀ σ z = z}
    mul_mem' := fun {a b} ha hb σ ↦ by rw [map_mul, ha σ, hb σ]
    one_mem' := fun σ ↦ map_one _
    add_mem' := fun {a b} ha hb σ ↦ by rw [map_add, ha σ, hb σ]
    zero_mem' := fun σ ↦ map_zero _
    algebraMap_mem' := fun k σ ↦ AlgEquiv.commutes (orbitDiagGalAct M 𝔫 c₀ σ) k }

/-- **The twisted `μ`-model function field `L^μ`** for orbit `c₀` (wrapper structure so its
`Field` instance has no diamond with `Subalgebra.toCommRing`). -/
structure OrbitTwistedField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type where
  val : (orbitTwistedSubalgebra M 𝔫 c₀ : Type)

lemma OrbitTwistedField.ext {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {x y : OrbitTwistedField M 𝔫 c₀} (h : x.val.1 = y.val.1) :
    x = y := by
  cases x; cases y; congr 1; exact Subtype.ext h

/-- Generic parameter `τ₀` of `U'_{c₀, muLine}` used for complex evaluation of `L^μ`. -/
def orbitTwistedTau (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : HilbertHalfSpace F :=
  (exists_generic_orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).choose

lemma orbitK1_point_orbitTwistedTau_genericPoint (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left specCPt =
      genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have hd := (exists_generic_orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).choose_spec.2
  have h1 : closure (Set.range fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left specCPt) =
      Set.univ := hd.closure_range
  have h_rng : Set.range (fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left specCPt) =
      {((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left specCPt} := by
    ext x; simp
  rw [h_rng] at h1
  exact ((genericPoint_spec (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))).eq
    (isGenericPoint_def.mpr (h1.trans Set.top_eq_univ.symm))).symm

/-- Evaluation ring hom `OrbitCompositumRing M 𝔫 c₀ →+* ℂ` at `orbitTwistedTau`. -/
def orbitCompositumEvalC (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitCompositumRing M 𝔫 c₀ →+* ℂ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  letI : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let pt := ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left
  let hpt := orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀
  let fL : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →ₐ[M.KGlob] ℂ :=
    { toRingHom := (genericPtFieldMap pt hpt).hom
      commutes' := fun k ↦ by
        change (genericPtFieldMap pt hpt).hom (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) k) =
          orbitKGlobToComplex M k
        dsimp only [orbitK1ConstHom, orbitKGlobToComplex]
        exact RingHom.congr_fun
          (genericPtFieldMap_comp_schemeConstFieldHom M (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)) _
            pt hpt (Over.w ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)))) k }
  let fR : OrbitEcyc M 𝔫 →ₐ[M.KGlob] ℂ :=
    { toRingHom := orbitEcycToComplex M 𝔫
      commutes' := fun k ↦ RingHom.congr_fun (orbitEcycToComplex_comp_kGlobToOrbitEcyc M 𝔫) k }
  (Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom

lemma orbitCompositumEvalC_tmul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (a : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField)
    (b : OrbitEcyc M 𝔫) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    orbitCompositumEvalC M 𝔫 c₀ (a ⊗ₜ[M.KGlob] b) =
      genericPtFieldMap ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left
        (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀) a * orbitEcycToComplex M 𝔫 b := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  dsimp only [orbitCompositumEvalC]
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- Equivalence between `OrbitTwistedField M 𝔫 c₀` and `orbitTwistedSubalgebra M 𝔫 c₀`. -/
def orbitTwistedEquiv (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitTwistedField M 𝔫 c₀ ≃ (orbitTwistedSubalgebra M 𝔫 c₀ : Type) where
  toFun := OrbitTwistedField.val
  invFun := OrbitTwistedField.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingOrbitTwistedField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    CommRing (OrbitTwistedField M 𝔫 c₀) :=
  (orbitTwistedEquiv M 𝔫 c₀).commRing

@[simp] lemma OrbitTwistedField.val_zero (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    ((0 : OrbitTwistedField M 𝔫 c₀).val : OrbitCompositumRing M 𝔫 c₀) = 0 := rfl

@[simp] lemma OrbitTwistedField.val_one (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    ((1 : OrbitTwistedField M 𝔫 c₀).val : OrbitCompositumRing M 𝔫 c₀) = 1 := rfl

@[simp] lemma OrbitTwistedField.val_add (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (x y : OrbitTwistedField M 𝔫 c₀) :
    ((x + y).val : OrbitCompositumRing M 𝔫 c₀) = x.val.1 + y.val.1 := rfl

@[simp] lemma OrbitTwistedField.val_mul (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (x y : OrbitTwistedField M 𝔫 c₀) :
    ((x * y).val : OrbitCompositumRing M 𝔫 c₀) = x.val.1 * y.val.1 := rfl

/-- Inclusion `OrbitTwistedField M 𝔫 c₀ →+* OrbitCompositumRing M 𝔫 c₀`. -/
def orbitTwistedValHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitTwistedField M 𝔫 c₀ →+* OrbitCompositumRing M 𝔫 c₀ where
  toFun x := x.val.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma orbitTwistedValHom_injective (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Function.Injective (orbitTwistedValHom M 𝔫 c₀) :=
  fun _ _ h ↦ OrbitTwistedField.ext h

/-- Complex field evaluation `L^μ →+* ℂ` at `orbitTwistedTau`. -/
def orbitTwistedFieldEvalC (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitTwistedField M 𝔫 c₀ →+* ℂ :=
  (orbitCompositumEvalC M 𝔫 c₀).comp (orbitTwistedValHom M 𝔫 c₀)

/-- Unconditional `Field` structure on `OrbitTwistedField M 𝔫 c₀` (`L^μ`), without assuming
linear disjointness `K(U'_{c₀, muLine}) ∩ OrbitEcyc = M.KGlob`. -/
instance instFieldOrbitTwistedField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    Field (OrbitTwistedField M 𝔫 c₀) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  have : IsGalois M.KGlob (OrbitEcyc M 𝔫) := isGalois_orbitEcyc M 𝔫
  have : Nontrivial (OrbitTwistedField M 𝔫 c₀) :=
    (orbitTwistedFieldEvalC M 𝔫 c₀).domain_nontrivial
  have hunit : ∀ x : OrbitTwistedField M 𝔫 c₀, x ≠ 0 → IsUnit x := fun x hx ↦ by
    have hx_val : x.val.1 ≠ 0 := fun h0 ↦ hx (OrbitTwistedField.ext h0)
    have hinv_x : ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫,
        Algebra.TensorProduct.congr (orbitK1ScaleAut M 𝔫 c₀ (orbitCycChar M 𝔫 σ)) σ x.val.1 =
          x.val.1 := x.val.2
    have hu : IsUnit x.val.1 := isUnit_of_ne_zero_of_forall_congr_eq
      ((orbitK1ScaleAut M 𝔫 c₀).comp (orbitCycChar M 𝔫))
      (fun σ y hy ↦ dominantFunctionFieldMap_orbitK1ScaleAct_eq_of_isAlgebraic M 𝔫 c₀ _ y hy)
      hx_val hinv_x
    obtain ⟨u, hu_eq⟩ := hu
    have hu_inv : ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫,
        orbitDiagGalAct M 𝔫 c₀ σ (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ) =
          (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ) := fun σ ↦ by
      have h1 : orbitDiagGalAct M 𝔫 c₀ σ (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ) * (u : _) = 1 := by
        have hσx : orbitDiagGalAct M 𝔫 c₀ σ x.val.1 = x.val.1 := x.val.2 σ
        rw [hu_eq, ← hσx, ← hu_eq, ← map_mul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
      calc orbitDiagGalAct M 𝔫 c₀ σ (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ)
          = (orbitDiagGalAct M 𝔫 c₀ σ (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ) * (u : _)) *
              (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ) := by
            rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = (u⁻¹ : (OrbitCompositumRing M 𝔫 c₀)ˣ) := by rw [h1, one_mul]
    refine isUnit_iff_exists_inv.mpr ⟨⟨⟨(u⁻¹ : _), hu_inv⟩⟩, ?_⟩
    apply OrbitTwistedField.ext
    rw [OrbitTwistedField.val_mul, OrbitTwistedField.val_one, ← hu_eq, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  exact Field.ofIsUnitOrEqZero fun x ↦ (em (x = 0)).symm.imp_left (hunit x)

end TwistedFieldDef

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
