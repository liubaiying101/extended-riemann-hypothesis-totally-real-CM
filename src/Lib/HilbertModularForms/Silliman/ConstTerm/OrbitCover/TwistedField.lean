module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedFieldDef
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1FunctionField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Twisted `μ`-Model Function Field `L^μ` — `K(Z_{c₀})`-Structure and `OrbitG0`-Action (`TwistedField`)

Builds on `TwistedFieldDef` to supply the algebra, finiteness, `OrbitG0`-action, complex evaluation
compatibility, and twisted constants property for `OrbitTwistedField M 𝔫 c₀` (`L^μ`):
1. `kZToTwistedField : K(Z_{c₀}) →+* L^μ` and `finiteDimensional_orbitTwistedField`.
2. `orbitTwistedFieldAct : OrbitG0 M 𝔫 c₀ → (L^μ ≃+* L^μ)` with `_one`, `_mul`, `_fromBase`.
3. `orbitTwistedFieldEvalC_fromBase`: compatibility of `orbitTwistedFieldEvalC` with
   `(orbitBaseClosure.point (orbitTwistedTau)).left`.
4. `OrbitK1ConstantsPropμ`: states that `M.KGlob` is algebraically closed in `L^μ` (assumed nowhere).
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

section TwistedField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Field embedding `K(Z_{c₀}) →+* L^μ` (`z ↦ orbitK1ToBase^*(z) ⊗ 1`). -/
def kZToTwistedField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    (orbitBaseScheme M 𝔫 c₀).functionField →+* OrbitTwistedField M 𝔫 c₀ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  { toFun := fun z ↦
      ⟨⟨(dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left z) ⊗ₜ[M.KGlob] 1,
        show ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫, orbitDiagGalAct M 𝔫 c₀ σ _ = _ from
        fun σ ↦ by
          simp only [orbitDiagGalAct, MonoidHom.coe_mk, OneHom.coe_mk,
            Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.map_tmul,
            map_one]
          congr 1
          change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ≫
            dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ (orbitCycChar M 𝔫 σ)).asIso.hom) z = _
          rw [← dominantFunctionFieldMap_comp,
            dominantFunctionFieldMap_congr' (orbitK1ScaleAct_toBase M 𝔫 c₀ _)]⟩⟩
    map_one' := OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left 1) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_one, map_one]; exact Algebra.TensorProduct.one_def.symm)
    map_mul' := fun x y ↦ OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left (x * y)) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_mul, map_mul]
      change _ = (_ ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫)) * (_ ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one])
    map_zero' := OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left 0) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_zero, map_zero, TensorProduct.zero_tmul])
    map_add' := fun x y ↦ OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left (x + y)) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_add, map_add, TensorProduct.add_tmul]) }

/-- Constant field embedding `M.KGlob →+* L^μ`. -/
def kGlobToTwistedField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : M.KGlob →+* OrbitTwistedField M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  (kZToTwistedField M 𝔫 c₀).comp (orbitBaseConstHom M 𝔫 c₀)

theorem finiteDimensional_orbitTwistedField (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
      (kZToTwistedField M 𝔫 c₀).toAlgebra
    FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let KZ := (orbitBaseScheme M 𝔫 c₀).functionField
  let KT := (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField
  let : Algebra M.KGlob KT := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra KZ KT := (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom.toAlgebra
  have : FiniteDimensional KZ KT := finiteDimensional_orbitK1_functionField M 𝔫 c₀ (muLine P 𝔫)
  have : FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := finiteDimensional_orbitEcyc M 𝔫
  have : Module.Finite KT (OrbitCompositumRing M 𝔫 c₀) :=
    inferInstanceAs (Module.Finite KT (KT ⊗[M.KGlob] OrbitEcyc M 𝔫))
  have : Module.Finite KZ (OrbitCompositumRing M 𝔫 c₀) := Module.Finite.trans KT _
  let : Algebra KZ (OrbitTwistedField M 𝔫 c₀) := (kZToTwistedField M 𝔫 c₀).toAlgebra
  let L : OrbitTwistedField M 𝔫 c₀ →ₗ[KZ] OrbitCompositumRing M 𝔫 c₀ :=
    { toFun := orbitTwistedValHom M 𝔫 c₀
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul]
        change ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left c) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫)) * x.val.1 = c • x.val.1
        generalize x.val.1 = z
        induction z using TensorProduct.inductionOn with
        | add u v ihu ihv => rw [mul_add, smul_add, ihu, ihv]
        | tmul u v =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
            Algebra.smul_def]
          rfl }
  exact FiniteDimensional.of_injective L (orbitTwistedValHom_injective M 𝔫 c₀)

/-- `M.KGlob`-algebra automorphism of `K(U'_{c₀, muLine})` induced by `orbitK1Act h`. -/
def orbitK1G0Aut (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField ≃ₐ[M.KGlob]
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  { toFun := (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom).hom
    invFun := (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h⁻¹).asIso.hom).hom
    left_inv := fun x ↦ by
      change (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom ≫
        dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h⁻¹).asIso.hom) x = x
      rw [← dominantFunctionFieldMap_comp,
        dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h⁻¹).asIso.hom ≫
          (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom = 𝟙 _ by
            change (orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h⁻¹).left ≫
              (orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h).left = 𝟙 _
            rw [← Over.comp_left, ← orbitK1ActOver_mul, mul_inv_cancel, orbitK1ActOver_one]; rfl),
        dominantFunctionFieldMap_id]; rfl
    right_inv := fun x ↦ by
      change (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h⁻¹).asIso.hom ≫
        dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom) x = x
      rw [← dominantFunctionFieldMap_comp,
        dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom ≫
          (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h⁻¹).asIso.hom = 𝟙 _ by
            change (orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h).left ≫
              (orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h⁻¹).left = 𝟙 _
            rw [← Over.comp_left, ← orbitK1ActOver_mul, inv_mul_cancel, orbitK1ActOver_one]; rfl),
        dominantFunctionFieldMap_id]; rfl
    map_mul' := map_mul _
    map_add' := map_add _
    commutes' := fun k ↦ RingHom.congr_fun (orbitK1Act_comp_constHom M 𝔫 c₀ (muLine P 𝔫) h) k }

/-- Induced `OrbitG0`-automorphism of `OrbitCompositumRing M 𝔫 c₀`. -/
def orbitCompositumG0Aut (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    OrbitCompositumRing M 𝔫 c₀ ≃ₐ[M.KGlob] OrbitCompositumRing M 𝔫 c₀ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  Algebra.TensorProduct.congr (orbitK1G0Aut M 𝔫 c₀ h) AlgEquiv.refl

private lemma orbitCompositumG0Aut_comm_diag (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) (z : OrbitCompositumRing M 𝔫 c₀) :
    orbitDiagGalAct M 𝔫 c₀ σ (orbitCompositumG0Aut M 𝔫 c₀ h z) =
      orbitCompositumG0Aut M 𝔫 c₀ h (orbitDiagGalAct M 𝔫 c₀ σ z) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  induction z using TensorProduct.inductionOn with
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]
  | tmul x y =>
    simp only [orbitDiagGalAct, orbitCompositumG0Aut, MonoidHom.coe_mk, OneHom.coe_mk,
      Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.map_tmul]
    congr 1
    change (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom ≫
      dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ (orbitCycChar M 𝔫 σ)).asIso.hom) x =
      (dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ (orbitCycChar M 𝔫 σ)).asIso.hom ≫
        dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom) x
    rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
      dominantFunctionFieldMap_congr' (orbitK1ScaleAct_comm_orbitK1Act M 𝔫 c₀ _ h).symm]

/-- `OrbitG0`-action on `OrbitTwistedField M 𝔫 c₀` by ring automorphisms compatible with
`orbitBaseAct`. -/
def orbitTwistedFieldAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    OrbitTwistedField M 𝔫 c₀ ≃+* OrbitTwistedField M 𝔫 c₀ where
  toFun x := ⟨⟨orbitCompositumG0Aut M 𝔫 c₀ h x.val.1, fun σ ↦ by
    rw [orbitCompositumG0Aut_comm_diag, x.val.2 σ]⟩⟩
  invFun x := ⟨⟨orbitCompositumG0Aut M 𝔫 c₀ h⁻¹ x.val.1, fun σ ↦ by
    rw [orbitCompositumG0Aut_comm_diag, x.val.2 σ]⟩⟩
  left_inv x := OrbitTwistedField.ext <| by
    let : IsDomain M.OGlob := M.isDomain_OGlob
    let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    change orbitCompositumG0Aut M 𝔫 c₀ h⁻¹ (orbitCompositumG0Aut M 𝔫 c₀ h x.val.1) = x.val.1
    generalize x.val.1 = z
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | tmul a b =>
      simp only [orbitCompositumG0Aut, Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
        Algebra.TensorProduct.map_tmul]
      congr 1; exact (orbitK1G0Aut M 𝔫 c₀ h).left_inv a
  right_inv x := OrbitTwistedField.ext <| by
    let : IsDomain M.OGlob := M.isDomain_OGlob
    let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    change orbitCompositumG0Aut M 𝔫 c₀ h (orbitCompositumG0Aut M 𝔫 c₀ h⁻¹ x.val.1) = x.val.1
    generalize x.val.1 = z
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | tmul a b =>
      simp only [orbitCompositumG0Aut, Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
        Algebra.TensorProduct.map_tmul]
      congr 1; exact (orbitK1G0Aut M 𝔫 c₀ h).right_inv a
  map_mul' _ _ := OrbitTwistedField.ext (map_mul _ _ _)
  map_add' _ _ := OrbitTwistedField.ext (map_add _ _ _)

theorem orbitTwistedFieldAct_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (x : OrbitTwistedField M 𝔫 c₀) :
    orbitTwistedFieldAct M 𝔫 c₀ 1 x = x := by
  apply OrbitTwistedField.ext
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  change orbitCompositumG0Aut M 𝔫 c₀ 1 x.val.1 = x.val.1
  generalize x.val.1 = z
  induction z using TensorProduct.inductionOn with
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | tmul a b =>
    simp only [orbitCompositumG0Aut, Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
      Algebra.TensorProduct.map_tmul]
    congr 1
    change dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) 1).asIso.hom a = a
    rw [dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) 1).asIso.hom = 𝟙 _ by
      rw [map_one]; rfl), dominantFunctionFieldMap_id]; rfl

theorem orbitTwistedFieldAct_mul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h₁ h₂ : OrbitG0 M 𝔫 c₀) (x : OrbitTwistedField M 𝔫 c₀) :
    orbitTwistedFieldAct M 𝔫 c₀ (h₁ * h₂) x =
      orbitTwistedFieldAct M 𝔫 c₀ h₂ (orbitTwistedFieldAct M 𝔫 c₀ h₁ x) := by
  apply OrbitTwistedField.ext
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  change orbitCompositumG0Aut M 𝔫 c₀ (h₁ * h₂) x.val.1 =
    orbitCompositumG0Aut M 𝔫 c₀ h₂ (orbitCompositumG0Aut M 𝔫 c₀ h₁ x.val.1)
  generalize x.val.1 = z
  induction z using TensorProduct.inductionOn with
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | tmul a b =>
    simp only [orbitCompositumG0Aut, Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
      Algebra.TensorProduct.map_tmul]
    congr 1
    change dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) (h₁ * h₂)).asIso.hom a =
      (dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h₁).asIso.hom ≫
        dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h₂).asIso.hom) a
    rw [← dominantFunctionFieldMap_comp,
      dominantFunctionFieldMap_congr' (show (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h₂).asIso.hom ≫
        (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h₁).asIso.hom =
        (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) (h₁ * h₂)).asIso.hom by rw [map_mul]; rfl)]

theorem orbitTwistedFieldAct_fromBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀)
    (z : letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) :=
        isIntegral_orbitBaseScheme M 𝔫 c₀
      (orbitBaseScheme M 𝔫 c₀).functionField) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    orbitTwistedFieldAct M 𝔫 c₀ h (kZToTwistedField M 𝔫 c₀ z) =
      kZToTwistedField M 𝔫 c₀ (dominantFunctionFieldMap (orbitBaseAct M 𝔫 c₀ h).asIso.hom z) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  apply OrbitTwistedField.ext
  change orbitCompositumG0Aut M 𝔫 c₀ h
      ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left z) ⊗ₜ[M.KGlob] 1) =
    (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
      (dominantFunctionFieldMap (orbitBaseAct M 𝔫 c₀ h).asIso.hom z)) ⊗ₜ[M.KGlob] 1
  simp only [orbitCompositumG0Aut, Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
    Algebra.TensorProduct.map_tmul]
  congr 1
  change (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ≫
      dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom) z =
    (dominantFunctionFieldMap (orbitBaseAct M 𝔫 c₀ h).asIso.hom ≫
      dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left) z
  have hcomm : (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom ≫
        (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left =
      (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom :=
    congrArg Over.Hom.left (orbitK1ActOver_toBase M 𝔫 c₀ (muLine P 𝔫) h)
  rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
    dominantFunctionFieldMap_congr' hcomm]

theorem orbitTwistedFieldEvalC_fromBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    Spec.map (CommRingCat.ofHom (orbitTwistedFieldEvalC M 𝔫 c₀)) ≫
      Spec.map (CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀)) ≫
        (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀)) =
      ((orbitBaseClosure M 𝔫 c₀).point (orbitTwistedTau M 𝔫 c₀)).left := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have hcomp : CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀) ≫
        CommRingCat.ofHom (orbitTwistedFieldEvalC M 𝔫 c₀) =
      dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ≫
        genericPtFieldMap ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (orbitTwistedTau M 𝔫 c₀)).left
          (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀) := by
    ext z
    change orbitCompositumEvalC M 𝔫 c₀
        ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left z) ⊗ₜ[M.KGlob] 1) = _
    rw [orbitCompositumEvalC_tmul, map_one, mul_one]; rfl
  rw [← Category.assoc, ← Spec.map_comp, hcomp, Spec.map_comp, Category.assoc,
    specMap_dominantFunctionFieldMap_comp_fromSpecStalk, ← Category.assoc,
    specMap_genericPtFieldMap_fromSpecStalk, ← Over.comp_left, orbitK1ToBase_point]

/-- Twisted constants property for `L^μ = OrbitTwistedField M 𝔫 c₀`: `M.KGlob` is algebraically
closed in `OrbitTwistedField M 𝔫 c₀`.

Assumed NOWHERE in `TrueCover`.
Proof template (Design2): `GlobL1Field.isAlgClosedIn_L1_glob` (`GlobL1Field.lean:137`),
`CompositumField.isAlgClosedIn_L1` (`CompositumField.lean:147`), and `GlobLU1Field.lean`
(embed `L^μ` into `Frac(FormalQSeries F M_lev M.KGlob)` via the `M.KGlob`-rational `q`-expansion
at `∞` and apply `isAlgClosedIn_fractionRing_formalQSeries`). -/
def OrbitK1ConstantsPropμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Prop :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : Algebra M.KGlob (OrbitTwistedField M 𝔫 c₀) := (kGlobToTwistedField M 𝔫 c₀).toAlgebra
  ∀ x : OrbitTwistedField M 𝔫 c₀, IsIntegral M.KGlob x →
    x ∈ Set.range (algebraMap M.KGlob (OrbitTwistedField M 𝔫 c₀))

end TwistedField

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
