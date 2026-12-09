module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1FunctionField
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedField
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Abstract Function-Field Data over `K(Z_{c₀})` (`OrbitFieldData`)

Bundles the exact function-field input needed to build the normal orbit cover `Norm_{Z_{c₀}}(L)`,
its `OrbitG0`-action over `Spec M.OGlob`, its generic complex point `Spec ℂ ⟶ Norm_{Z_{c₀}}(L)`,
and the global true cover + codimension-`≥ 2` abelian open:
1. `OrbitFieldData M 𝔫 c₀`: field `L`, `K(Z_{c₀}) →+* L`, `FiniteDimensional K(Z_{c₀}) L`,
   `OrbitG0`-action by ring automorphisms compatible with `orbitBaseAct`, and a generic complex
   evaluation `L →+* ℂ` over `(orbitBaseClosure.point tau).left`.
2. `orbitFieldDataOfFam M 𝔫 c₀ T`: untwisted function field `K(U'_{c₀, T})`.
3. `orbitFieldDataμ M 𝔫 c₀`: twisted `μ`-model function field `L^μ = OrbitTwistedField M 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitFieldData

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Finite field extension `L / K(Z_{c₀})` equipped with an `OrbitG0`-action compatible with
`orbitBaseAct` and a complex evaluation `L →+* ℂ` over `(orbitBaseClosure.point tau).left`. -/
structure OrbitFieldData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type 1 where
  L : Type
  [instField : Field L]
  fromBase :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    (orbitBaseScheme M 𝔫 c₀).functionField →+* L
  finiteDimensional :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField L := fromBase.toAlgebra
    FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField L
  act : OrbitG0 M 𝔫 c₀ → (L ≃+* L)
  act_one : ∀ x : L, act 1 x = x
  act_mul : ∀ (h₁ h₂ : OrbitG0 M 𝔫 c₀) (x : L), act (h₁ * h₂) x = act h₂ (act h₁ x)
  act_fromBase :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    ∀ (h : OrbitG0 M 𝔫 c₀) (z : (orbitBaseScheme M 𝔫 c₀).functionField),
      act h (fromBase z) = fromBase (dominantFunctionFieldMap (orbitBaseAct M 𝔫 c₀ h).asIso.hom z)
  tau : HilbertHalfSpace F
  evalC : L →+* ℂ
  evalC_fromBase :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    Spec.map (CommRingCat.ofHom evalC) ≫ Spec.map (CommRingCat.ofHom fromBase) ≫
        (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀)) =
      ((orbitBaseClosure M 𝔫 c₀).point tau).left

attribute [instance] OrbitFieldData.instField

lemma orbitK1_point_choose_genericPoint (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    ((orbitK1Closure M 𝔫 c₀ T).point
        (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left specCPt =
      genericPoint (orbitK1Scheme M 𝔫 c₀ T) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  have hd := (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose_spec.2
  have h1 : closure (Set.range fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ T).point
        (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left specCPt) = Set.univ :=
    hd.closure_range
  have h_rng : Set.range (fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ T).point
        (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left specCPt) =
      {((orbitK1Closure M 𝔫 c₀ T).point
        (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left specCPt} := by ext x; simp
  rw [h_rng] at h1
  exact ((genericPoint_spec (orbitK1Scheme M 𝔫 c₀ T)).eq
    (isGenericPoint_def.mpr (h1.trans Set.top_eq_univ.symm))).symm

/-- Untwisted `OrbitFieldData` from the function field `K(U'_{c₀, T})` of any torsion family `T`. -/
def orbitFieldDataOfFam (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : OrbitFieldData M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  letI : IsDominant (orbitK1ToBase M 𝔫 c₀ T).left := isDominant_orbitK1ToBase M 𝔫 c₀ T
  { L := (orbitK1Scheme M 𝔫 c₀ T).functionField
    fromBase := (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left).hom
    finiteDimensional := finiteDimensional_orbitK1_functionField M 𝔫 c₀ T
    act := fun h ↦
      { toFun := (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h).asIso.hom).hom
        invFun := (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h⁻¹).asIso.hom).hom
        left_inv := fun x ↦ by
          change (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h).asIso.hom ≫
            dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h⁻¹).asIso.hom) x = x
          rw [← dominantFunctionFieldMap_comp,
            dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ T h⁻¹).asIso.hom ≫
              (orbitK1Act M 𝔫 c₀ T h).asIso.hom = 𝟙 _ by
                change (orbitK1ActOver M 𝔫 c₀ T h⁻¹).left ≫ (orbitK1ActOver M 𝔫 c₀ T h).left = 𝟙 _
                rw [← Over.comp_left, ← orbitK1ActOver_mul, mul_inv_cancel, orbitK1ActOver_one]; rfl),
            dominantFunctionFieldMap_id]; rfl
        right_inv := fun x ↦ by
          change (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h⁻¹).asIso.hom ≫
            dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h).asIso.hom) x = x
          rw [← dominantFunctionFieldMap_comp,
            dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ T h).asIso.hom ≫
              (orbitK1Act M 𝔫 c₀ T h⁻¹).asIso.hom = 𝟙 _ by
                change (orbitK1ActOver M 𝔫 c₀ T h).left ≫ (orbitK1ActOver M 𝔫 c₀ T h⁻¹).left = 𝟙 _
                rw [← Over.comp_left, ← orbitK1ActOver_mul, inv_mul_cancel, orbitK1ActOver_one]; rfl),
            dominantFunctionFieldMap_id]; rfl
        map_mul' := map_mul _
        map_add' := map_add _ }
    act_one := fun x ↦ by
      change dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T 1).asIso.hom x = x
      rw [dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ T 1).asIso.hom = 𝟙 _ by
        rw [map_one]; rfl), dominantFunctionFieldMap_id]; rfl
    act_mul := fun h₁ h₂ x ↦ by
      change dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T (h₁ * h₂)).asIso.hom x =
        (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h₁).asIso.hom ≫
          dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h₂).asIso.hom) x
      rw [← dominantFunctionFieldMap_comp,
        dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ T h₂).asIso.hom ≫
          (orbitK1Act M 𝔫 c₀ T h₁).asIso.hom =
          (orbitK1Act M 𝔫 c₀ T (h₁ * h₂)).asIso.hom by rw [map_mul]; rfl)]
    act_fromBase := fun h z ↦ by
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left ≫
          dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ T h).asIso.hom) z =
        (dominantFunctionFieldMap (orbitBaseAct M 𝔫 c₀ h).asIso.hom ≫
          dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left) z
      have hcomm : (orbitK1Act M 𝔫 c₀ T h).asIso.hom ≫ (orbitK1ToBase M 𝔫 c₀ T).left =
          (orbitK1ToBase M 𝔫 c₀ T).left ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom :=
        congrArg Over.Hom.left (orbitK1ActOver_toBase M 𝔫 c₀ T h)
      rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
        dominantFunctionFieldMap_congr' hcomm]
    tau := (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose
    evalC := (genericPtFieldMap
      ((orbitK1Closure M 𝔫 c₀ T).point (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left
      (orbitK1_point_choose_genericPoint M 𝔫 c₀ T)).hom
    evalC_fromBase := by
      have h1 : CommRingCat.ofHom (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left).hom =
          dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left := rfl
      have h2 : CommRingCat.ofHom (genericPtFieldMap
            ((orbitK1Closure M 𝔫 c₀ T).point (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left
            (orbitK1_point_choose_genericPoint M 𝔫 c₀ T)).hom =
          genericPtFieldMap
            ((orbitK1Closure M 𝔫 c₀ T).point (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose).left
            (orbitK1_point_choose_genericPoint M 𝔫 c₀ T) := rfl
      rw [h1, h2, specMap_dominantFunctionFieldMap_comp_fromSpecStalk, ← Category.assoc,
        specMap_genericPtFieldMap_fromSpecStalk, ← Over.comp_left, orbitK1ToBase_point] }

/-- Twisted `μ`-model `OrbitFieldData` from `L^μ = OrbitTwistedField M 𝔫 c₀`. -/
def orbitFieldDataμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitFieldData M 𝔫 c₀ where
  L := OrbitTwistedField M 𝔫 c₀
  fromBase := kZToTwistedField M 𝔫 c₀
  finiteDimensional := finiteDimensional_orbitTwistedField M 𝔫 c₀
  act := orbitTwistedFieldAct M 𝔫 c₀
  act_one := orbitTwistedFieldAct_one M 𝔫 c₀
  act_mul := orbitTwistedFieldAct_mul M 𝔫 c₀
  act_fromBase := orbitTwistedFieldAct_fromBase M 𝔫 c₀
  tau := orbitTwistedTau M 𝔫 c₀
  evalC := orbitTwistedFieldEvalC M 𝔫 c₀
  evalC_fromBase := orbitTwistedFieldEvalC_fromBase M 𝔫 c₀

end OrbitFieldData

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
