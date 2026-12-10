module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GaloisIntegralDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrGeom
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Base-Change Chart Uniqueness & Constant Helpers for `YOrbUnrQExp` (`YOrbUnrQExpHelpers`)

Provides the abstract base-change chart lemmas `ringHom_eq_of_bcChart`, `lift_bcChart_left_right`,
`yOrbμ_germ_toOpenO`, and `mapFrac_oGlob_toKUnr_eq` (keeping `YOrbUnrQExp.lean` cleanly under
360 LOC and free of `AdicCompletion` `Module`-instance diamonds).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section YOrbUnrQExpHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Abstract uniqueness of ring homs out of a base-changed affine chart `Γ(X ×_{Spec O} Spec R', W')`
from agreement on pullback sections `fst.app W s` and base constants `toOpenR' r`. -/
lemma ringHom_eq_of_bcChart {O R' C : Type} [CommRing O] [CommRing R'] [Algebra O R'] [CommRing C]
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of O)) {W : X.Opens} (hW : IsAffineOpen W)
    {f g : Γ(bcScheme sX R', bcFst sX R' ⁻¹ᵁ W) →+* C}
    (hL : ∀ s : Γ(X, W), f ((bcFst sX R').app W s) = g ((bcFst sX R').app W s))
    (hR : ∀ r : R', f (toOpenR' sX R' (bcFst sX R' ⁻¹ᵁ W) r) = g (toOpenR' sX R' (bcFst sX R' ⁻¹ᵁ W) r)) :
    f = g := by
  let _ := openAlgebraO sX W
  let _ := bcOpenAlgebraO sX R' (bcFst sX R' ⁻¹ᵁ W)
  let e := (pullbackTensorEquivOfIsAffineOpen sX (R' := R') hW).toRingEquiv
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨t, rfl⟩ := e.surjective x
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => rw [e.map_add, f.map_add, g.map_add, hu, hv]
  | tmul s r =>
    have hm : e (s ⊗ₜ[O] r) = (bcFst sX R').app W s * toOpenR' sX R' (bcFst sX R' ⁻¹ᵁ W) r :=
      pullbackTensorHom_tmul sX R' W s r
    rw [hm, f.map_mul, g.map_mul, hL s, hR r]

/-- Abstract left/right evaluation of a `TensorProduct.lift` across `pullbackTensorEquivOfIsAffineOpen`. -/
lemma lift_bcChart_left_right {O R' C : Type} [CommRing O] [CommRing R'] [Algebra O R']
    [CommRing C] [Algebra O C] {X : Scheme.{0}} (sX : X ⟶ Spec (.of O)) {W : X.Opens} (hW : IsAffineOpen W)
    (fL : letI := openAlgebraO sX W; Γ(X, W) →ₐ[O] C) (fR : R' →ₐ[O] C) :
    letI := openAlgebraO sX W; letI := bcOpenAlgebraO sX R' (bcFst sX R' ⁻¹ᵁ W)
    let Φ : Γ(bcScheme sX R', bcFst sX R' ⁻¹ᵁ W) →+* C :=
      (Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom.comp
        (pullbackTensorEquivOfIsAffineOpen sX (R' := R') hW).symm.toRingHom
    (∀ s : Γ(X, W), Φ ((bcFst sX R').app W s) = fL s) ∧
    (∀ r : R', Φ (toOpenR' sX R' (bcFst sX R' ⁻¹ᵁ W) r) = fR r) := by
  let _ := openAlgebraO sX W; let _ := bcOpenAlgebraO sX R' (bcFst sX R' ⁻¹ᵁ W)
  let e := (pullbackTensorEquivOfIsAffineOpen sX (R' := R') hW).toRingEquiv
  refine ⟨fun s ↦ ?_, fun r ↦ ?_⟩
  · have hpb : (bcFst sX R').app W s = e (s ⊗ₜ[O] (1 : R')) := by
      have h := (pullbackTensorHom_tmul sX R' W s (1 : R')).symm
      rw [map_one, mul_one] at h; exact h
    change Algebra.TensorProduct.lift fL fR (fun _ _ ↦ Commute.all _ _) (e.symm ((bcFst sX R').app W s)) = fL s
    rw [hpb, e.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · have hpb : toOpenR' sX R' (bcFst sX R' ⁻¹ᵁ W) r = e ((1 : Γ(X, W)) ⊗ₜ[O] r) := by
      have h := (pullbackTensorHom_tmul sX R' W (1 : Γ(X, W)) r).symm
      rw [map_one, one_mul] at h; exact h
    change Algebra.TensorProduct.lift fL fR (fun _ _ ↦ Commute.all _ _) (e.symm (toOpenR' sX R' (bcFst sX R' ⁻¹ᵁ W) r)) = fR r
    rw [hpb, e.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

lemma yOrbμ_germ_toOpenO (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (W : (yOrbμ M 𝔫 c₀).Opens)
    (hxW : letI := isIntegral_yOrbμ M 𝔫 c₀; genericPoint (yOrbμ M 𝔫 c₀) ∈ W) (o : M.OGlob) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : Nonempty W := ⟨⟨genericPoint (yOrbμ M 𝔫 c₀), hxW⟩⟩
    yOrbμFunctionFieldEquiv M 𝔫 c₀ (((yOrbμ M 𝔫 c₀).germToFunctionField W).hom
      (toOpenO (yOrbBaseμ M 𝔫 c₀) W o)) =
      kGlobToTwistedField M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o) := by
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have _ : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (yOrbμ M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.toAlgebra
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  let _ : Nonempty W := ⟨⟨genericPoint (yOrbμ M 𝔫 c₀), hxW⟩⟩
  rw [germ_toOpenO_eq_toStalkO (yOrbBaseμ M 𝔫 c₀) W hxW o]
  have hst : toStalkO (yOrbBaseμ M 𝔫 c₀) (genericPoint (yOrbμ M 𝔫 c₀)) o =
      (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom
        (orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o)) := by
    have hconst : orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o) =
        toStalkO (orbitBaseBase M 𝔫 c₀) (genericPoint (orbitBaseScheme M 𝔫 c₀)) o := by
      rw [orbitBaseConstHom, schemeConstFieldHom_algebraMap]; rfl
    rw [hconst]
    have h1 := ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀) ⊤)
      (toGlobalO (orbitBaseBase M 𝔫 c₀) o)
    have h3 : ((yOrbμ M 𝔫 c₀).germToFunctionField (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ ⊤)).hom
        ((yOrbToBaseμ M 𝔫 c₀).app ⊤ (toGlobalO (orbitBaseBase M 𝔫 c₀) o)) =
        toStalkO (yOrbBaseμ M 𝔫 c₀) (genericPoint (yOrbμ M 𝔫 c₀)) o := rfl
    exact h3.symm.trans h1.symm
  rw [hst]
  exact (yOrbμFunctionFieldEquiv M 𝔫 c₀).commutes (orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob o))

lemma mapFrac_oGlob_toKUnr_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F M_hi U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi (KUnr U)) := isDomain_formalQSeries
    (mapFracFormalQSeriesRing M_hi (IsFractionRing.injective U.S.OUnr (KUnr U))).comp
        (mapFracFormalQSeriesRing M_hi U.S.toUnr_injective) =
      (mapFracFormalQSeriesRing M_hi (toKUnr U).injective).comp
        (mapFracFormalQSeriesRing M_hi (IsFractionRing.injective U.G.OGlob U.G.KGlob)) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDomain (FormalQSeries F M_hi U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi (KUnr U)) := isDomain_formalQSeries
  refine IsFractionRing.ringHom_ext (A := FormalQSeries F M_hi U.G.OGlob)
    (K := FractionRing (FormalQSeries F M_hi U.G.OGlob)) fun q ↦ ?_
  change mapFracFormalQSeriesRing M_hi (IsFractionRing.injective U.S.OUnr (KUnr U))
      (mapFracFormalQSeriesRing M_hi U.S.toUnr_injective (algebraMap _ _ q)) =
    mapFracFormalQSeriesRing M_hi (toKUnr U).injective
      (mapFracFormalQSeriesRing M_hi (IsFractionRing.injective U.G.OGlob U.G.KGlob) (algebraMap _ _ q))
  simp only [mapFracFormalQSeriesRing_algebraMap]
  congr 1; ext ν; exact toKUnr_algebraMap U (q.coeff ν)

end YOrbUnrQExpHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
