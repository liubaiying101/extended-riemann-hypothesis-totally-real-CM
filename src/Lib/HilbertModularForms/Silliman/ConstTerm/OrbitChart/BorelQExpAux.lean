module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI

/-!
# Borel Action and Function-Field Equivariance Helpers (`BorelQExpAux`)

Proves that if `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` with `h = QuotientGroup.mk γ : OrbitG0 U.G 𝔫 c₀`
satisfies `γ * g = g * b` for some `b ∈ BorelPlus F` (acting on `ℍ^F` as `τ ↦ s τ + t`), then on
`K(yOrbUnr U 𝔫 o)` the complexified general-`γ` `q`-expansion `yOrbUnrQExpO` transforms under
`(yOrbUnrAct U 𝔫 o h)` via `borelQSeriesFracHom hs t`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section BorelQExpAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every `b ∈ BorelPlus F` acts on `ℍ^F` as `borelMat s t` with `s = b₀₀ / b₁₁` totally positive. -/
lemma borelMat_of_mem_borelPlus {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) :
    let s := (b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
    let t := (b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1
    ∃ hs : NumberField.IsTotallyPositive s,
      ∀ τ : HilbertHalfSpace F,
        b • τ = borelMat s t (ne_zero_of_isTotallyPositive hs) • τ := by
  obtain ⟨hpos, h10⟩ := mem_BorelPlus_iff.mp hb
  have hdet : NumberField.IsTotallyPositive (b.det : F) := mem_GL2Plus_iff.mp hpos
  have hdet_eq : (b.det : F) = (b : Matrix (Fin 2) (Fin 2) F) 0 0 *
      (b : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have hb11_ne : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := fun h0 ↦ by
    have := ne_zero_of_isTotallyPositive hdet; rw [hdet_eq, h0, mul_zero] at this; exact this rfl
  have hs : NumberField.IsTotallyPositive
      ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hw_det : 0 < realEmb w (b.det : F) := NumberField.isTotallyPositive_iff.mp hdet w hw
    rw [hdet_eq, map_mul] at hw_det
    have hw11 : realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) ≠ 0 :=
      (map_ne_zero (realEmb w)).mpr hb11_ne
    have hsq : 0 < realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) ^ 2 := sq_pos_of_ne_zero hw11
    change 0 < realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1)
    rw [map_div₀]
    have heq : realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 0 0) /
        realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) =
        (realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 0 0) *
          realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1)) /
          realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) ^ 2 := by
      field_simp [hw11]
    rw [heq]; exact div_pos hw_det hsq
  refine ⟨hs, fun τ ↦ ?_⟩
  ext w
  rw [borelMat_smul_coe hs _ τ w, smul_apply,
    UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hpos w)]
  have hw11 : (realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hb11_ne)
  have hto (i j : Fin 2) : (toGLReal w b : Matrix (Fin 2) (Fin 2) ℝ) i j =
      realEmb w ((b : Matrix (Fin 2) (Fin 2) F) i j) := rfl
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hto, h10, map_zero,
    Complex.ofReal_zero, zero_mul, zero_add, map_div₀, Complex.ofReal_div]
  field_simp [hw11]

/-- `borelQSeriesHom` is injective. -/
lemma borelQSeriesHom_injective {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F)) :
    Function.Injective (borelQSeriesHom hs t hMs) := by
  classical
  have hs0 : s ≠ 0 := ne_zero_of_isTotallyPositive hs
  intro f g hfg
  ext ν
  have h1 := congrArg (fun q : FormalQSeries F M' ℂ ↦ q.coeff (posSupportMul hs hMs ν)) hfg
  have hm : s⁻¹ * (posSupportMul hs hMs ν).1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
    change s⁻¹ * (s * ν.1) ∈ _; rw [inv_mul_cancel_left₀ hs0]; exact ν.2.1
  change (if h : s⁻¹ * (posSupportMul hs hMs ν).1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
      f.coeff (posSupportInv hs (posSupportMul hs hMs ν) h) * _ else 0) =
    (if h : s⁻¹ * (posSupportMul hs hMs ν).1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
      g.coeff (posSupportInv hs (posSupportMul hs hMs ν) h) * _ else 0) at h1
  simp only [hm, ↓reduceDIte] at h1
  have hν : posSupportInv hs (posSupportMul hs hMs ν) hm = ν :=
    Subtype.ext (by change s⁻¹ * (s * ν.1) = ν.1; exact inv_mul_cancel_left₀ hs0 _)
  rw [hν] at h1
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1

/-- Induced homomorphism on fraction fields `Frac(FormalQSeries F M ℂ) →+* Frac(FormalQSeries F M' ℂ)`. -/
def borelQSeriesFracHom {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F)) :
    FractionRing (FormalQSeries F M ℂ) →+* FractionRing (FormalQSeries F M' ℂ) :=
  IsFractionRing.lift (A := FormalQSeries F M ℂ)
    (g := (algebraMap (FormalQSeries F M' ℂ) (FractionRing (FormalQSeries F M' ℂ))).comp
      (borelQSeriesHom hs t hMs))
    ((IsFractionRing.injective (FormalQSeries F M' ℂ) _).comp (borelQSeriesHom_injective hs t hMs))

lemma borelQSeriesFracHom_algebraMap {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (f : FormalQSeries F M ℂ) :
    borelQSeriesFracHom hs t hMs (algebraMap (FormalQSeries F M ℂ) _ f) =
      algebraMap (FormalQSeries F M' ℂ) _ (borelQSeriesHom hs t hMs f) :=
  IsFractionRing.lift_algebraMap (A := FormalQSeries F M ℂ)
    (g := (algebraMap (FormalQSeries F M' ℂ) (FractionRing (FormalQSeries F M' ℂ))).comp
      (borelQSeriesHom hs t hMs))
    ((IsFractionRing.injective (FormalQSeries F M' ℂ) _).comp (borelQSeriesHom_injective hs t hMs)) f

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `orbitK1Closure.point` depends only on the `OrbitG0`-class of `γ ∈ diamondOrbitSubgroup`. -/
lemma orbitK1Closure_point_eq_of_mk_eq (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {γ₁ γ₂ : diamondOrbitSubgroup P 𝔫 c₀}
    (hmk : (QuotientGroup.mk γ₁ : OrbitG0 M 𝔫 c₀) = QuotientGroup.mk γ₂)
    (τ : HilbertHalfSpace F) :
    (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((γ₁ : GL (Fin 2) F) • τ) =
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((γ₂ : GL (Fin 2) F) • τ) := by
  refine (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).hom_ext fun k ↦ ?_
  rw [ReducedClosure.point_comp_proj, ReducedClosure.point_comp_proj]
  rcases k with j | ⟨j, t⟩
  · have hmk' : (QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ j.1 * γ₁) : OrbitG0 M 𝔫 c₀) =
        QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ j.1 * γ₂) := by
      simp only [QuotientGroup.mk_mul, hmk]
    have hinv := etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀ hmk' j.2 τ
    apply Over.OverMorphism.ext
    change (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • ((γ₁ : GL (Fin 2) F) • τ)) =
      (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • ((γ₂ : GL (Fin 2) F) • τ))
    rw [← gl2_mul_smul, ← gl2_mul_smul]
    simpa only [orbitElem, Subgroup.coe_mul, mul_assoc] using hinv.1
  · have hmk' : (QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ j.1 * γ₁) : OrbitG0 M 𝔫 c₀) =
        QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ j.1 * γ₂) := by
      simp only [QuotientGroup.mk_mul, hmk]
    have hinv := etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀ hmk' j.2 τ
    apply Over.OverMorphism.ext
    dsimp only [orbitK1Pts, orbitTorsionPts]
    have _ : IsClosedImmersion (rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).left :=
      isClosedImmersion_rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)
    rw [← cancel_mono (rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).left,
      rmTorsionComplexPt_comp_ι, rmTorsionComplexPt_comp_ι, ← gl2_mul_smul, ← gl2_mul_smul]
    have hmul1 : orbitElem M 𝔫 c₀ j.1 j.2 * (γ₁ : GL (Fin 2) F) =
        orbitRep P 𝔫 c₀ j.2 * ↑(orbitG0Rep M 𝔫 c₀ j.1 * γ₁) := by
      simp [orbitElem, mul_assoc]
    have hmul2 : orbitElem M 𝔫 c₀ j.1 j.2 * (γ₂ : GL (Fin 2) F) =
        orbitRep P 𝔫 c₀ j.2 * ↑(orbitG0Rep M 𝔫 c₀ j.1 * γ₂) := by
      simp [orbitElem, mul_assoc]
    rw [hmul1, hmul2]
    exact hinv.2.1 (torsIdxRep t.1) (torsIdxRep_mem P 𝔫 (orbitClass 𝔫 c₀ j.2) t.1)

/-- Equivariance of `yOrbμFunctionFieldEquiv` with respect to `yOrbActμ` and `orbitTwistedFieldAct`. -/
lemma yOrbμFunctionFieldEquiv_act (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    letI := isIntegral_yOrbμ M 𝔫 c₀
    ∀ x : (yOrbμ M 𝔫 c₀).functionField,
      yOrbμFunctionFieldEquiv M 𝔫 c₀ ((dominantFunctionFieldMap (yOrbActμ M 𝔫 c₀ h).asIso.hom).hom x) =
        orbitTwistedFieldAct M 𝔫 c₀ h (yOrbμFunctionFieldEquiv M 𝔫 c₀ x) := by
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let L := OrbitTwistedField M 𝔫 c₀
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField L := (kZToTwistedField M 𝔫 c₀).toAlgebra
  have _ : FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField L :=
    finiteDimensional_orbitTwistedField M 𝔫 c₀
  let σ : yOrbμ M 𝔫 c₀ ⟶ yOrbμ M 𝔫 c₀ := (yOrbActμ M 𝔫 c₀ h).asIso.hom
  let hN : (yOrbμ M 𝔫 c₀).functionField ⟶ CommRingCat.of L :=
    normFunctionFieldHom (orbitBaseScheme M 𝔫 c₀) L
  let f₁ : (yOrbμ M 𝔫 c₀).functionField ⟶ CommRingCat.of L :=
    dominantFunctionFieldMap σ ≫ hN
  let f₂ : (yOrbμ M 𝔫 c₀).functionField ⟶ CommRingCat.of L :=
    hN ≫ CommRingCat.ofHom (orbitTwistedFieldAct M 𝔫 c₀ h).toRingHom
  have hsp : Spec.map f₁ ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) =
      Spec.map f₂ ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) := by
    have hstep1 : Spec.map f₁ ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) =
        (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ σ := by
      dsimp only [f₁]
      rw [Spec.map_comp, Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk σ,
        ← Category.assoc]
      exact congrArg (· ≫ σ)
        (specMap_normFunctionFieldHom_comp_fromSpecStalk (orbitBaseScheme M 𝔫 c₀) L)
    have hstep2 : (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ σ =
        Spec.map (CommRingCat.ofHom (orbitTwistedFieldAct M 𝔫 c₀ h).toRingHom) ≫
          (yOrbSrcμ M 𝔫 c₀).toNormalization := by
      change (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)).toNormalization ≫
        yOrbActHomOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h = _
      rw [yOrbActHomOfField, Scheme.Hom.toNormalization_normalizationDesc]; rfl
    have hstep3 : Spec.map (CommRingCat.ofHom (orbitTwistedFieldAct M 𝔫 c₀ h).toRingHom) ≫
          (yOrbSrcμ M 𝔫 c₀).toNormalization =
        Spec.map f₂ ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) := by
      change Spec.map (CommRingCat.ofHom (orbitTwistedFieldAct M 𝔫 c₀ h).toRingHom) ≫
        (normSrc (orbitBaseScheme M 𝔫 c₀) L).toNormalization = _
      rw [← specMap_normFunctionFieldHom_comp_fromSpecStalk (orbitBaseScheme M 𝔫 c₀) L,
        ← Category.assoc, ← Spec.map_comp]; rfl
    exact hstep1.trans (hstep2.trans hstep3)
  obtain ⟨W, hW, hηW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : (yOrbμ M 𝔫 c₀).Opens))
    (Set.mem_univ (genericPoint (yOrbμ M 𝔫 c₀)))
  let _ : Nonempty W := ⟨⟨genericPoint (yOrbμ M 𝔫 c₀), hηW⟩⟩
  let _ : Algebra Γ(yOrbμ M 𝔫 c₀, W) (yOrbμ M 𝔫 c₀).functionField :=
    ((yOrbμ M 𝔫 c₀).germToFunctionField W).hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbμ M 𝔫 c₀, W) (yOrbμ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbμ M 𝔫 c₀) W hW
  have hpre_st : (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) ⁻¹ᵁ W = ⊤ :=
    Scheme.fromSpecStalk_preimage_eq_top hηW
  have hf_eq : f₁.hom = f₂.hom := by
    refine IsFractionRing.ringHom_ext (A := Γ(yOrbμ M 𝔫 c₀, W)) (K := (yOrbμ M 𝔫 c₀).functionField) fun s ↦ ?_
    have hcomp_app (f : (yOrbμ M 𝔫 c₀).functionField ⟶ CommRingCat.of L) :
        (Spec.map f ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀))).appLE W ⊤
          (by rw [Scheme.Hom.comp_preimage, hpre_st, Scheme.Hom.preimage_top]) ≫
          (Scheme.ΓSpecIso (.of L)).hom =
        (yOrbμ M 𝔫 c₀).germToFunctionField W ≫ f := by
      rw [← Scheme.Hom.appLE_comp_appLE (Spec.map f) _ W ⊤ ⊤ hpre_st.ge le_top, Category.assoc]
      have h1 : ((yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀))).appLE W ⊤ hpre_st.ge =
          (yOrbμ M 𝔫 c₀).germToFunctionField W ≫ (Scheme.ΓSpecIso (yOrbμ M 𝔫 c₀).functionField).inv := by
        change _ ≫ (Spec _).presheaf.map _ = _
        rw [Scheme.fromSpecStalk_app hηW, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
      have h2 : (Spec.map f).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of L)).hom =
          (Scheme.ΓSpecIso (yOrbμ M 𝔫 c₀).functionField).hom ≫ f := by
        simp only [Scheme.Hom.appLE]; exact (Category.id_comp _).trans (Scheme.ΓSpecIso_naturality f)
      rw [h2, h1, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv, Iso.inv_hom_id, Category.id_comp]
    have hmor : (yOrbμ M 𝔫 c₀).germToFunctionField W ≫ f₁ = (yOrbμ M 𝔫 c₀).germToFunctionField W ≫ f₂ := by
      rw [← hcomp_app f₁, ← hcomp_app f₂]; congr 2
    exact ConcreteCategory.congr_hom hmor s
  exact fun x ↦ RingHom.congr_fun hf_eq x

end BorelQExpAux

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
