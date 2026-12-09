module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNExactCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueGlobal
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
import Mathlib.Tactic.HaveI

/-!
# `trueGlobalCover`, `trueGlobalCoverμ`, `levelCoverTrue`, and Constants Props (`OrbitCover` 8)

- `trueGlobalCoverOfField M 𝔫 D : MuNGlobalCover M 𝔫` and `levelCoverOfField U 𝔫 D`;
- `trueGlobalCover M 𝔫 T` and `levelCoverOfFam U 𝔫 T` (generic untwisted torsion family `T`);
- `trueGlobalCoverμ M 𝔫` and **`levelCoverTrue U 𝔫 := levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)`**:
  the true level cover over the twisted `μ`-model field `L^μ = OrbitTwistedField`, whose `∞`-cusp
  descends to `M.KGlob`;
- `OrbitK1ConstantsProp M 𝔫 T c₀` (untwisted, preserved) and `OrbitK1ConstantsPropμ M 𝔫 c₀`
  (twisted `L^μ`, from `TwistedField.lean`), neither assumed anywhere.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] MvPolynomial.gradedAlgebra

section TrueLevelCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isNormalScheme_yTrueOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    IsNormalScheme (yTrueOfField M 𝔫 D) :=
  @isNormalScheme_sigma _ (yTrueCompOfField M 𝔫 D) fun o ↦
    @isNormalScheme_sigma _ (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) fun _ ↦
      isNormalScheme_yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)

theorem isProper_yTrueBaseOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) :
    IsProper (yTrueBaseOfField M 𝔫 D) := by
  have : IsFinite (yTrueToProjOfField M 𝔫 D) := isFinite_yTrueToProjOfField M 𝔫 D
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob)) :=
    isProper_proj_toSpecCoeff M.OGlob (MuNGlobalCoord M 𝔫)
  rw [← yTrueToProjOfField_toSpecCoeff]
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

/-- Global cover `MuNGlobalCover M 𝔫` built from any orbit function-field family `D`. -/
def trueGlobalCoverOfField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)) : MuNGlobalCover M 𝔫 := by
  classical
  letI : Fintype (OrbitIndex 𝔫) := Fintype.ofFinite _
  letI : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  letI : ∀ o : OrbitIndex 𝔫, Fintype (OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)) :=
    fun _ ↦ Fintype.ofFinite _
  letI : Fintype (MuNGlobalCoord M 𝔫) := Fintype.ofFinite _
  haveI : IsNormalScheme (yTrueOfField M 𝔫 D) := isNormalScheme_yTrueOfField M 𝔫 D
  haveI : IsReduced (yTrueOfField M 𝔫 D) := inferInstance
  haveI : IsFinite (yTrueToProjOfField M 𝔫 D) := isFinite_yTrueToProjOfField M 𝔫 D
  haveI : IsProper (yTrueBaseOfField M 𝔫 D) := isProper_yTrueBaseOfField M 𝔫 D
  haveI : LocallyOfFiniteType (yTrueBaseOfField M 𝔫 D) := inferInstance
  exact
    { G := TrueCoverGroup M 𝔫
      H₁ := (OrbitFiberProd.proj (trueProj M 𝔫) (QuotientGroup.mk 1 : OrbitIndex 𝔫)).ker
      eDia := (OrbitFiberProd.quotKerEquiv (trueProj M 𝔫) (QuotientGroup.mk 1 : OrbitIndex 𝔫)
        fun o ↦ TwistedWreathExt.proj_surjective (orbitG0Proj_surjective M 𝔫 (orbitBaseClass 𝔫 o))).trans
        (MulEquiv.inv (NarrowRayClassGroup 𝔫))
      σ := MuNGlobalCoord M 𝔫
      Y' := yTrueOfField M 𝔫 D
      sY' := yTrueBaseOfField M 𝔫 D
      σY' := yTrueActOfField M 𝔫 D
      hσY'_over := yTrueActOfField_over M 𝔫 D
      f_theta := yTrueToProjOfField M 𝔫 D
      hf_over := yTrueToProjOfField_toSpecCoeff M 𝔫 D }

/-- `S7LevelCoverInput` over `O_unr` from any orbit function-field family `D`. -/
def levelCoverOfField (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    S7LevelCoverInput p F 𝔫 :=
  mkS7LevelCoverInputOfGlobalCover U 𝔫 (trueGlobalCoverOfField U.G 𝔫 D)

/-! ### Generic torsion family `T` (untwisted `K(U'_{c₀, T})`) -/

theorem isNormalScheme_yTrue (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) : IsNormalScheme (yTrue M 𝔫 T) :=
  isNormalScheme_yTrueOfField M 𝔫 _

theorem isProper_yTrueBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) : IsProper (yTrueBase M 𝔫 T) :=
  isProper_yTrueBaseOfField M 𝔫 _

/-- Global cover `MuNGlobalCover M 𝔫` built from the untwisted function fields `K(U'_{c_o, T})`. -/
def trueGlobalCover (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) : MuNGlobalCover M 𝔫 :=
  trueGlobalCoverOfField M 𝔫 (fun o ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o) T)

variable (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (T : TorsFam P 𝔫)

theorem trueGlobalCover_G : (trueGlobalCover M 𝔫 T).G = TrueCoverGroup M 𝔫 := rfl

theorem trueGlobalCover_Y' : (trueGlobalCover M 𝔫 T).Y' = yTrue M 𝔫 T := rfl

theorem trueGlobalCover_sY' : (trueGlobalCover M 𝔫 T).sY' = yTrueBase M 𝔫 T := rfl

theorem trueGlobalCover_σ : (trueGlobalCover M 𝔫 T).σ = MuNGlobalCoord M 𝔫 := rfl

theorem trueGlobalCover_f_theta : (trueGlobalCover M 𝔫 T).f_theta = yTrueToProj M 𝔫 T := rfl

theorem trueGlobalCover_σY' (g : TrueCoverGroup M 𝔫) :
    (trueGlobalCover M 𝔫 T).σY' g = yTrueAct M 𝔫 T g := rfl

/-- `S7LevelCoverInput` over `O_unr` from the untwisted global cover of a torsion family `T`. -/
def levelCoverOfFam (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : TorsFam P 𝔫) : S7LevelCoverInput p F 𝔫 :=
  levelCoverOfField U 𝔫 (fun o ↦ orbitFieldDataOfFam U.G 𝔫 (orbitBaseClass 𝔫 o) T)

/-! ### Twisted `μ`-model global cover and `levelCoverTrue` -/

theorem isNormalScheme_yTrueμ : IsNormalScheme (yTrueμ M 𝔫) :=
  isNormalScheme_yTrueOfField M 𝔫 (orbitFieldFamμ M 𝔫)

theorem isProper_yTrueBaseμ : IsProper (yTrueBaseμ M 𝔫) :=
  isProper_yTrueBaseOfField M 𝔫 (orbitFieldFamμ M 𝔫)

/-- **Global twisted `μ`-model cover** `MuNGlobalCover M 𝔫` built from `Y_orb^μ(c_o) = Norm(Z, L^μ)`. -/
def trueGlobalCoverμ : MuNGlobalCover M 𝔫 :=
  trueGlobalCoverOfField M 𝔫 (orbitFieldFamμ M 𝔫)

theorem trueGlobalCoverμ_G : (trueGlobalCoverμ M 𝔫).G = TrueCoverGroup M 𝔫 := rfl

theorem trueGlobalCoverμ_Y' : (trueGlobalCoverμ M 𝔫).Y' = yTrueμ M 𝔫 := rfl

theorem trueGlobalCoverμ_sY' : (trueGlobalCoverμ M 𝔫).sY' = yTrueBaseμ M 𝔫 := rfl

theorem trueGlobalCoverμ_σ : (trueGlobalCoverμ M 𝔫).σ = MuNGlobalCoord M 𝔫 := rfl

theorem trueGlobalCoverμ_f_theta : (trueGlobalCoverμ M 𝔫).f_theta = yTrueToProjμ M 𝔫 := rfl

theorem trueGlobalCoverμ_σY' (g : TrueCoverGroup M 𝔫) :
    (trueGlobalCoverμ M 𝔫).σY' g = yTrueActμ M 𝔫 g := rfl

/-- **The true level cover**: `S7LevelCoverInput` over `O_unr` built from the twisted `μ`-model
function field `L^μ = OrbitTwistedField` (whose `∞`-cusp descends to `M.KGlob`). -/
def levelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    S7LevelCoverInput p F 𝔫 :=
  levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)

theorem levelCoverTrue_eq (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    levelCoverTrue U 𝔫 = mkS7LevelCoverInputOfGlobalCover U 𝔫 (trueGlobalCoverμ U.G 𝔫) :=
  rfl

/-- Constants map `M.OGlob →+* K(U'_{c₀, T})`. -/
def orbitK1ConstMap (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    M.OGlob →+* (orbitK1Scheme M 𝔫 c₀ T).functionField :=
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  letI : Nonempty (⊤ : (orbitK1Scheme M 𝔫 c₀ T).Opens) :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ T).point (yOrbTau M 𝔫 c₀ T)).left specCPt, trivial⟩⟩
  ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (orbitK1Base M 𝔫 c₀ T).appTop ≫
    (orbitK1Scheme M 𝔫 c₀ T).germToFunctionField ⊤).hom

/-- Untwisted constants property (never assumed): `M.OGlob` is algebraically closed in
`K(U'_{c₀, T})`. See `OrbitK1ConstantsPropμ` for the twisted `L^μ` analogue. -/
def OrbitK1ConstantsProp (c₀ : NarrowClassGroup F) : Prop :=
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  ∀ x : (orbitK1Scheme M 𝔫 c₀ T).functionField,
    (∃ q : Polynomial M.OGlob, q ≠ 0 ∧ q.eval₂ (orbitK1ConstMap M 𝔫 T c₀) x = 0) →
      x ∈ Subfield.closure (Set.range (orbitK1ConstMap M 𝔫 T c₀))

end TrueLevelCover

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
