module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.UnrBaseChangeGeom
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GaloisIntegralDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Generic Unramified Base-Change Integral `q`-Expansions

Generalizes `OrbitQExp/YOrbUnrQExp.lean`: for any integral scheme `X` over `Spec U.G.OGlob` whose
`U.S.OUnr`-base change `pullback sX (gUnr U)` is integral, given an affine open `W ⊆ X` containing
`genericPoint X`, a field embedding `φK : U.G.KGlob →+* X.functionField` compatible with
`toStalkO sX (genericPoint X)`, and compatible integral/generic `q`-expansions `qExpO` / `qExpK`
on `X.functionField`, constructs:
1. `unrQExpO : (pullback sX (gUnr U)).functionField →+* FractionRing (FormalQSeries F M U.S.OUnr)`
2. `unrQExpO_germ` (chart pullback compatibility)
3. `unrQExpO_toGlobal` (compatibility with `dominantFunctionFieldMap (pullback.fst sX (gUnr U))`)
4. `unrQExpO_const` (compatibility with `U.S.OUnr`-constants via `toStalkO`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section UnrQExpGeneric

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (U : S7CommonUnramifiedSetup P p m_aux hpm)
  {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob))
  (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  (W : X.Opens) (hW : IsAffineOpen W) (hηW : genericPoint X ∈ W)
  (φK : U.G.KGlob →+* X.functionField)
  (hφK : ∀ a : U.G.OGlob, toStalkO sX (genericPoint X) a = φK (algebraMap U.G.OGlob U.G.KGlob a))
  (qExpO :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
    X.functionField →+* FractionRing (FormalQSeries F M U.G.OGlob))
  (qExpK :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
    X.functionField →+* FractionRing (FormalQSeries F M U.G.KGlob))
  (hqExpO_toK :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
    (mapFracFormalQSeriesRing M (IsFractionRing.injective U.G.OGlob U.G.KGlob)).comp qExpO = qExpK)
  (hqExpK_const :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
    ∀ k : U.G.KGlob, qExpK (φK k) =
      algebraMap (FormalQSeries F M U.G.KGlob) _ (FormalQSeries.constHom k))

/-- Left `U.G.OGlob`-algebra map `Γ(X, W) →ₐ[U.G.OGlob] Frac(FormalQSeries F M U.S.OUnr)`. -/
def unrChartLeftAlg :
    letI := openAlgebraO sX W
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F M U.S.OUnr)) :=
      ((algebraMap (FormalQSeries F M U.S.OUnr) _).comp
        (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
    Γ(X, W) →ₐ[U.G.OGlob] FractionRing (FormalQSeries F M U.S.OUnr) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI := openAlgebraO sX W
  letI : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
  letI : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M (KUnr U)) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F M U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F M U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  { toRingHom := (mapFracFormalQSeriesRing M U.S.toUnr_injective).comp
      (qExpO.comp (X.germToFunctionField W).hom)
    commutes' := fun a ↦ by
      change mapFracFormalQSeriesRing M U.S.toUnr_injective
          (qExpO ((X.germToFunctionField W).hom (toOpenO sX W a))) =
        algebraMap (FormalQSeries F M U.S.OUnr) _ (FormalQSeries.constHom (U.S.toUnr a))
      rw [germ_toOpenO_eq_toStalkO sX W hηW a, hφK a]
      apply (mapFracFormalQSeriesRing M (IsFractionRing.injective U.S.OUnr (KUnr U))).injective
      have h1 := RingHom.congr_fun (mapFrac_oGlob_toKUnr_eq U M)
        (qExpO (φK (algebraMap U.G.OGlob U.G.KGlob a)))
      rw [RingHom.comp_apply, RingHom.comp_apply] at h1
      have h2 := RingHom.congr_fun hqExpO_toK (φK (algebraMap U.G.OGlob U.G.KGlob a))
      rw [RingHom.comp_apply] at h2
      rw [h1, h2, hqExpK_const, mapFracFormalQSeriesRing_algebraMap,
        mapFracFormalQSeriesRing_algebraMap]
      congr 1; apply FormalQSeries.ext; funext ν
      change toKUnr U (if ν = PosSupport.zero _ then algebraMap U.G.OGlob U.G.KGlob a else 0) =
        algebraMap U.S.OUnr (KUnr U) (if ν = PosSupport.zero _ then U.S.toUnr a else 0)
      split_ifs
      · exact (toKUnr_algebraMap U a).symm
      · simp }

/-- Chart-level integral `q`-expansion
`Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W) →+* Frac(FormalQSeries F M U.S.OUnr)`. -/
def unrChartQExpO :
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W) →+*
      FractionRing (FormalQSeries F M U.S.OUnr) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI := openAlgebraO sX W
  letI := bcOpenAlgebraO sX U.S.OUnr (pullback.fst sX (gUnr U) ⁻¹ᵁ W)
  letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F M U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F M U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  let fR : U.S.OUnr →ₐ[U.G.OGlob] FractionRing (FormalQSeries F M U.S.OUnr) :=
    { toRingHom := (algebraMap (FormalQSeries F M U.S.OUnr) _).comp FormalQSeries.constHom
      commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift
      (unrChartLeftAlg U sX M W hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
      fR fun _ _ ↦ Commute.all _ _).toRingHom.comp
    (pullbackTensorEquivOfIsAffineOpen sX (R' := U.S.OUnr) hW).symm.toRingHom

private lemma unrChartQExpO_left (s : Γ(X, W)) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
    letI : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const
        ((pullback.fst sX (gUnr U)).app W s) =
      mapFracFormalQSeriesRing M U.S.toUnr_injective
        (qExpO ((X.germToFunctionField W).hom s)) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F M U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F M U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  (lift_bcChart_left_right sX (R' := U.S.OUnr) hW
    (unrChartLeftAlg U sX M W hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
    ⟨(algebraMap (FormalQSeries F M U.S.OUnr) _).comp FormalQSeries.constHom, fun _ ↦ rfl⟩).1 s

private lemma unrChartQExpO_right (r : U.S.OUnr) :
    letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const
        (toOpenR' sX U.S.OUnr (pullback.fst sX (gUnr U) ⁻¹ᵁ W) r) =
      algebraMap (FormalQSeries F M U.S.OUnr) _ (FormalQSeries.constHom r) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  letI : Algebra U.G.OGlob (FractionRing (FormalQSeries F M U.S.OUnr)) :=
    ((algebraMap (FormalQSeries F M U.S.OUnr) _).comp
      (FormalQSeries.constHom.comp U.S.toUnr)).toAlgebra
  (lift_bcChart_left_right sX (R' := U.S.OUnr) hW
    (unrChartLeftAlg U sX M W hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
    ⟨(algebraMap (FormalQSeries F M U.S.OUnr) _).comp FormalQSeries.constHom, fun _ ↦ rfl⟩).2 r

/-- Injectivity of the chart-level integral `q`-expansion `unrChartQExpO`. -/
lemma unrChartQExpO_injective :
    Function.Injective
      (unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let _ := openAlgebraO sX W
  let _ := bcOpenAlgebraO sX U.S.OUnr (pullback.fst sX (gUnr U) ⁻¹ᵁ W)
  let _ : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
  let _ : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M (KUnr U)) := isDomain_formalQSeries
  have _ : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  let e_pb := (pullbackTensorEquivOfIsAffineOpen sX (R' := U.S.OUnr) hW).toRingEquiv
  let fA : Γ(X, W) →+* X.functionField := (X.germToFunctionField W).hom
  have hfA_comm (a : U.G.OGlob) : fA (algebraMap U.G.OGlob Γ(X, W) a) =
      φK (algebraMap U.G.OGlob U.G.KGlob a) :=
    (germ_toOpenO_eq_toStalkO sX W hηW a).trans (hφK a)
  have hfA_inj : Function.Injective fA := IsFractionRing.injective Γ(X, W) X.functionField
  let hK_map := unrChartQExpHom (toKUnr U) φK M qExpK hqExpK_const e_pb fA hfA_comm
    (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U)
  have hK_inj : Function.Injective hK_map :=
    unrChartQExpHom_injective (toKUnr U) φK M qExpK hqExpK_const e_pb fA hfA_comm hfA_inj
      (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U)
      (IsFractionRing.injective U.S.OUnr (KUnr U)) U.S.flat_toUnr
  have hK_eq : mapFracFormalQSeries M (toKUnr U).injective =
      mapFracFormalQSeriesRing M (toKUnr U).injective :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F M U.G.KGlob)
      (K := FractionRing (FormalQSeries F M U.G.KGlob)) fun q ↦ by
      change mapFracFormalQSeries _ _ (algebraMap _ _ q) =
        mapFracFormalQSeriesRing _ _ (algebraMap _ _ q)
      rw [mapFracFormalQSeries_algebraMap, mapFracFormalQSeriesRing_algebraMap]
  have hcomp : (mapFracFormalQSeriesRing M (IsFractionRing.injective U.S.OUnr (KUnr U))).comp
      (unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const) = hK_map :=
    ringHom_eq_of_bcChart sX (R' := U.S.OUnr) hW (fun s ↦ by
      rw [RingHom.comp_apply, unrChartQExpO_left U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK
        hqExpK_const s]
      have hpb := pullbackTensorHom_tmul sX U.S.OUnr W s (1 : U.S.OUnr)
      rw [map_one, mul_one] at hpb
      have hL : hK_map ((pullback.fst sX (gUnr U)).app W s) =
          mapFracFormalQSeries M (toKUnr U).injective (qExpK (fA s)) := by
        rw [← hpb]; exact unrChartQExpHom_left (toKUnr U) φK M qExpK hqExpK_const e_pb fA hfA_comm
          (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U) s
      rw [hL]
      have h1 := RingHom.congr_fun (mapFrac_oGlob_toKUnr_eq U M) (qExpO (fA s))
      dsimp only [RingHom.comp_apply] at h1
      have h2 := RingHom.congr_fun hqExpO_toK (fA s)
      dsimp only [RingHom.comp_apply] at h2
      change mapFracFormalQSeriesRing M (IsFractionRing.injective U.S.OUnr (KUnr U))
          (mapFracFormalQSeriesRing M U.S.toUnr_injective (qExpO (fA s))) = _
      exact h1.trans (by rw [h2, ← hK_eq])) (fun r ↦ by
      rw [RingHom.comp_apply, unrChartQExpO_right U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK
        hqExpK_const r, mapFracFormalQSeriesRing_algebraMap]
      have hpb := pullbackTensorHom_tmul sX U.S.OUnr W (1 : Γ(X, W)) r
      rw [map_one, one_mul] at hpb
      have hR : hK_map (toOpenR' sX U.S.OUnr (pullback.fst sX (gUnr U) ⁻¹ᵁ W) r) =
          algebraMap (FormalQSeries F M (KUnr U)) _
            (FormalQSeries.constHom (algebraMap U.S.OUnr (KUnr U) r)) := by
        rw [← hpb]; exact unrChartQExpHom_right (toKUnr U) φK M qExpK hqExpK_const e_pb fA hfA_comm
          (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U) r
      rw [hR]; congr 1; apply FormalQSeries.ext; funext ν
      change algebraMap U.S.OUnr (KUnr U) (if ν = PosSupport.zero _ then r else 0) =
        if ν = PosSupport.zero _ then algebraMap U.S.OUnr (KUnr U) r else 0
      split_ifs <;> simp)
  exact Function.Injective.of_comp (f := mapFracFormalQSeriesRing M
    (IsFractionRing.injective U.S.OUnr (KUnr U))) (by rw [← RingHom.coe_comp, hcomp]; exact hK_inj)

/-- Generic function-field integral `q`-expansion
`(pullback sX (gUnr U)).functionField →+* FractionRing (FormalQSeries F M U.S.OUnr)`. -/
def unrQExpO [AlgebraicGeometry.IsIntegral (pullback sX (gUnr U))] :
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    (pullback sX (gUnr U)).functionField →+* FractionRing (FormalQSeries F M U.S.OUnr) :=
  letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  have hW' := (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).1
  have hxW' := (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).2
  letI : Nonempty (pullback.fst sX (gUnr U) ⁻¹ᵁ W : (pullback sX (gUnr U)).Opens) := ⟨⟨_, hxW'⟩⟩
  letI : Algebra Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W)
      (pullback sX (gUnr U)).functionField :=
    ((pullback sX (gUnr U)).germToFunctionField (pullback.fst sX (gUnr U) ⁻¹ᵁ W)).hom.toAlgebra
  haveI : IsFractionRing Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W)
      (pullback sX (gUnr U)).functionField :=
    functionField_isFractionRing_of_isAffineOpen (pullback sX (gUnr U)) _ hW'
  IsFractionRing.lift (A := Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W))
    (g := unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
    (unrChartQExpO_injective U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)

/-- Evaluation of `unrQExpO` on pulled-back chart sections `a : Γ(X, W)`. -/
theorem unrQExpO_germ [AlgebraicGeometry.IsIntegral (pullback sX (gUnr U))] (a : Γ(X, W)) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    letI : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
    letI : Nonempty (pullback.fst sX (gUnr U) ⁻¹ᵁ W : (pullback sX (gUnr U)).Opens) :=
      ⟨⟨_, (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).2⟩⟩
    unrQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const
        (((pullback sX (gUnr U)).germToFunctionField (pullback.fst sX (gUnr U) ⁻¹ᵁ W)).hom
          ((pullback.fst sX (gUnr U)).app W a)) =
      mapFracFormalQSeriesRing M U.S.toUnr_injective
        (qExpO ((X.germToFunctionField W).hom a)) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  let _ : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
  let _ : Nonempty (pullback.fst sX (gUnr U) ⁻¹ᵁ W : (pullback sX (gUnr U)).Opens) :=
    ⟨⟨_, (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).2⟩⟩
  let _ : Algebra Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W)
      (pullback sX (gUnr U)).functionField :=
    ((pullback sX (gUnr U)).germToFunctionField (pullback.fst sX (gUnr U) ⁻¹ᵁ W)).hom.toAlgebra
  have _ : IsFractionRing Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W)
      (pullback sX (gUnr U)).functionField :=
    functionField_isFractionRing_of_isAffineOpen (pullback sX (gUnr U)) _
      (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).1
  change IsFractionRing.lift (A := Γ(pullback sX (gUnr U), pullback.fst sX (gUnr U) ⁻¹ᵁ W))
      (g := unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
      (unrChartQExpO_injective U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
      (algebraMap _ (pullback sX (gUnr U)).functionField ((pullback.fst sX (gUnr U)).app W a)) = _
  rw [IsFractionRing.lift_algebraMap]
  exact unrChartQExpO_left U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const a

/-- Compatibility of `unrQExpO` with `dominantFunctionFieldMap (pullback.fst sX (gUnr U))`. -/
theorem unrQExpO_toGlobal [AlgebraicGeometry.IsIntegral (pullback sX (gUnr U))] :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDominant (pullback.fst sX (gUnr U)) := isDominant_pullbackFst_gUnr U sX
    letI : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    ∀ z : X.functionField,
      unrQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const
          ((dominantFunctionFieldMap (pullback.fst sX (gUnr U))).hom z) =
        mapFracFormalQSeriesRing M U.S.toUnr_injective (qExpO z) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have _ : IsDominant (pullback.fst sX (gUnr U)) := isDominant_pullbackFst_gUnr U sX
  let _ : IsDomain (FormalQSeries F M U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  let _ : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
  let _ : Nonempty (pullback.fst sX (gUnr U) ⁻¹ᵁ W : (pullback sX (gUnr U)).Opens) :=
    ⟨⟨_, (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).2⟩⟩
  let _ : Algebra Γ(X, W) X.functionField := (X.germToFunctionField W).hom.toAlgebra
  have _ : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  have hring : (unrQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const).comp
        (dominantFunctionFieldMap (pullback.fst sX (gUnr U))).hom =
      (mapFracFormalQSeriesRing M U.S.toUnr_injective).comp qExpO :=
    IsFractionRing.ringHom_ext (A := Γ(X, W)) fun a ↦ by
      change unrQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const
          ((dominantFunctionFieldMap (pullback.fst sX (gUnr U))).hom
            ((X.germToFunctionField W).hom a)) = _
      have hgerm : (dominantFunctionFieldMap (pullback.fst sX (gUnr U))).hom
            ((X.germToFunctionField W).hom a) =
          ((pullback sX (gUnr U)).germToFunctionField (pullback.fst sX (gUnr U) ⁻¹ᵁ W)).hom
            ((pullback.fst sX (gUnr U)).app W a) :=
        ConcreteCategory.congr_hom
          (germToFunctionField_comp_dominantFunctionFieldMap (pullback.fst sX (gUnr U)) W) a
      rw [hgerm]
      exact unrQExpO_germ U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const a
  exact fun z ↦ RingHom.congr_fun hring z

/-- `unrQExpO` maps `U.S.OUnr`-constants to constant formal `q`-series. -/
theorem unrQExpO_const [AlgebraicGeometry.IsIntegral (pullback sX (gUnr U))] (r : U.S.OUnr) :
    letI : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
    unrQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const
        (toStalkO (pullback.snd sX (gUnr U)) (genericPoint (pullback sX (gUnr U) : Scheme.{0})) r) =
      algebraMap (FormalQSeries F M U.S.OUnr) _ (FormalQSeries.constHom r) := by
  let _ : IsDomain (FormalQSeries F M U.S.OUnr) := isDomain_formalQSeries
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let W' := pullback.fst sX (gUnr U) ⁻¹ᵁ W
  let _ : Nonempty W' := ⟨⟨_, (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).2⟩⟩
  let _ : Algebra Γ(pullback sX (gUnr U), W') (pullback sX (gUnr U)).functionField :=
    ((pullback sX (gUnr U)).germToFunctionField W').hom.toAlgebra
  have _ : IsFractionRing Γ(pullback sX (gUnr U), W') (pullback sX (gUnr U)).functionField :=
    functionField_isFractionRing_of_isAffineOpen (pullback sX (gUnr U)) W'
      (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).1
  rw [← germ_toOpenO_eq_toStalkO (pullback.snd sX (gUnr U)) W'
    (isAffineOpen_and_mem_pullback_gUnr U sX W hW hηW).2 r]
  change IsFractionRing.lift (A := Γ(pullback sX (gUnr U), W'))
      (g := unrChartQExpO U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
      (unrChartQExpO_injective U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const)
      (algebraMap _ (pullback sX (gUnr U)).functionField
        (toOpenO (pullback.snd sX (gUnr U)) W' r)) = _
  rw [IsFractionRing.lift_algebraMap]
  exact unrChartQExpO_right U sX M W hW hηW φK hφK qExpO qExpK hqExpO_toK hqExpK_const r

end UnrQExpGeneric

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
