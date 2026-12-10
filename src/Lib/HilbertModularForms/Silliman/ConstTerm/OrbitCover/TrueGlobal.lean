module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNExactCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.MuLine
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits

/-!
# Global Cover `Y'_true = ∐_o ∐_q Y_orb(c_o)`

Parameterized by `D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o)` (`*OfField`),
specialized both to arbitrary untwisted torsion families `T` (`yTrue`, `yTrueAct`, …) and to the
twisted `μ`-model field `L^μ` (`yTrueμ`, `yTrueActμ`, …) used by `levelCoverTrue`.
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

section TrueGlobalOfField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)

/-- Per-orbit projections `TwistedWreathExt (orbitG0Proj …) →* NarrowRayClassGroup 𝔫`. -/
abbrev trueProj (o : OrbitIndex 𝔫) :
    TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o)) →* NarrowRayClassGroup 𝔫 :=
  TwistedWreathExt.proj (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o))

/-- Global cover group `G := OrbitFiberProd trueProj`. -/
abbrev TrueCoverGroup : Type := OrbitFiberProd (trueProj M 𝔫)

variable (D : ∀ o : OrbitIndex 𝔫, OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o))

/-- Per-orbit equal-weight finite map `yOrbOfField ⟶ Proj M.OGlob[X_{MuNGlobalCoord}]`. -/
def yOrbToGlobalProjOfField (o : OrbitIndex 𝔫) :
    yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) ⟶
      Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) :=
  letI : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  yOrbToProjOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) ≫
    segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)) (orbitSegreMult M 𝔫 o) ≫
    projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o

theorem isFinite_yOrbToGlobalProjOfField (o : OrbitIndex 𝔫) :
    IsFinite (yOrbToGlobalProjOfField M 𝔫 D o) := by
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  have : IsFinite (yOrbToProjOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) :=
    isFinite_yOrbToProjOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)
  have : IsClosedImmersion (segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o))
      (orbitSegreMult M 𝔫 o)) :=
    isClosedImmersion_segreDiagPow M.OGlob _ (orbitSegreMult_pos M 𝔫 o)
  have : IsClosedImmersion (projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o) :=
    isClosedImmersion_projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o
  change IsFinite (yOrbToProjOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) ≫
    segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)) (orbitSegreMult M 𝔫 o) ≫
    projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o)
  infer_instance

theorem yOrbToGlobalProjOfField_toSpecCoeff (o : OrbitIndex 𝔫) :
    yOrbToGlobalProjOfField M 𝔫 D o ≫
        Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) := by
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  dsimp only [yOrbToGlobalProjOfField]
  rw [Category.assoc, Category.assoc, projSigmaCoordIncl_toSpecCoeff, segreDiagPow_toSpecCoeff,
    yOrbToProjOfField_toSpecCoeff]

/-- Per-orbit diagonal aligning automorphism of `∐_q yOrbOfField`. -/
def yOrbCosetAlignAutOfField (o : OrbitIndex 𝔫) :
    Aut (∐ fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) :=
  let c₀ := orbitBaseClass 𝔫 o
  ⟨{ hom := Sigma.desc fun q ↦
       (yOrbActOfField M 𝔫 c₀ (D o) (orbitCosetAlignElem M 𝔫 o q)).asIso.hom ≫
       Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 c₀ (D o)) q
     inv := Sigma.desc fun q ↦
       (yOrbActOfField M 𝔫 c₀ (D o) (orbitCosetAlignElem M 𝔫 o q)).asIso.inv ≫
       Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 c₀ (D o)) q
     hom_inv_id := by
       apply Sigma.hom_ext; intro q
       rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
         Iso.hom_inv_id_assoc, Category.comp_id]
     inv_hom_id := by
       apply Sigma.hom_ext; intro q
       rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
         Iso.inv_hom_id_assoc, Category.comp_id] }⟩

/-- Per-orbit `orbitRep`-aligned twisted wreath action on `∐_q yOrbOfField`. -/
def yOrbTwistedActionOfField (o : OrbitIndex 𝔫) :
    TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o)) →*
      Aut (∐ fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) :=
  (MulAut.conj (yOrbCosetAlignAutOfField M 𝔫 D o)).toMonoidHom.comp
    (twistedWreathCoprodAction (yOrbActOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)))

theorem yOrbTwistedActionOfField_over (o : OrbitIndex 𝔫)
    (x : TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o))) :
    (yOrbTwistedActionOfField M 𝔫 D o x).asIso.hom ≫
        Sigma.desc (fun _ : OrbitQ 𝔫 ↦ yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) =
      Sigma.desc (fun _ : OrbitQ 𝔫 ↦ yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) := by
  let s := Sigma.desc (fun _ : OrbitQ 𝔫 ↦ yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o))
  have hhom : (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.hom ≫ s = s := by
    apply Sigma.hom_ext; intro q
    dsimp only [yOrbCosetAlignAutOfField, s]
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app]
    exact yOrbActOfField_over M 𝔫 (orbitBaseClass 𝔫 o) (D o) _
  have hinv : (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.inv ≫ s = s := by
    calc (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.inv ≫ s
        = (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.inv ≫
            (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.hom ≫ s := by rw [hhom]
      _ = s := Iso.inv_hom_id_assoc _ _
  have htw : (twistedWreathCoprodAction (yOrbActOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) x).asIso.hom ≫
      s = s :=
    twistedWreathCoprodAction_over _ _ (yOrbActOfField_over M 𝔫 (orbitBaseClass 𝔫 o) (D o)) x
  change ((yOrbCosetAlignAutOfField M 𝔫 D o).asIso.inv ≫
      (twistedWreathCoprodAction (yOrbActOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) x).asIso.hom ≫
      (yOrbCosetAlignAutOfField M 𝔫 D o).asIso.hom) ≫ s = s
  rw [Category.assoc, Category.assoc, hhom, htw, hinv]

/-- Orbit component `∐_{q : OrbitQ 𝔫} yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)`. -/
abbrev yTrueCompOfField (o : OrbitIndex 𝔫) : Scheme.{0} :=
  ∐ fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)

/-- Global cover `∐_o ∐_q yOrbOfField` over `Spec M.OGlob`. -/
abbrev yTrueOfField : Scheme.{0} := ∐ yTrueCompOfField M 𝔫 D

/-- Component inclusion `yOrbOfField ⟶ yTrueOfField` at `(o, q)`. -/
def yTrueιOfField (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) ⟶ yTrueOfField M 𝔫 D :=
  Sigma.ι (fun _ : OrbitQ 𝔫 ↦ yOrbOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)) q ≫
    Sigma.ι (yTrueCompOfField M 𝔫 D) o

instance isOpenImmersion_yTrueιOfField (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsOpenImmersion (yTrueιOfField M 𝔫 D o q) := by
  unfold yTrueιOfField; infer_instance

/-- Structure morphism `yTrueOfField ⟶ Spec M.OGlob`. -/
def yTrueBaseOfField : yTrueOfField M 𝔫 D ⟶ Spec (.of M.OGlob) :=
  Sigma.desc fun o ↦ Sigma.desc fun _ : OrbitQ 𝔫 ↦ yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o)

theorem yTrueιOfField_base (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueιOfField M 𝔫 D o q ≫ yTrueBaseOfField M 𝔫 D =
      yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o) := by
  rw [yTrueιOfField, yTrueBaseOfField, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
    colimit.ι_desc, Cofan.mk_ι_app]

/-- Equal-weight finite map `yTrueOfField ⟶ Proj M.OGlob[X_{MuNGlobalCoord}]`. -/
def yTrueToProjOfField :
    yTrueOfField M 𝔫 D ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) :=
  Sigma.desc fun o ↦ Sigma.desc fun _ : OrbitQ 𝔫 ↦ yOrbToGlobalProjOfField M 𝔫 D o

theorem yTrueιOfField_toProj (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueιOfField M 𝔫 D o q ≫ yTrueToProjOfField M 𝔫 D = yOrbToGlobalProjOfField M 𝔫 D o := by
  rw [yTrueιOfField, yTrueToProjOfField, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
    colimit.ι_desc, Cofan.mk_ι_app]

theorem isFinite_yTrueToProjOfField : IsFinite (yTrueToProjOfField M 𝔫 D) :=
  TauCeti.IsFinite.sigmaDesc fun o ↦
    TauCeti.IsFinite.sigmaDesc fun _ ↦ isFinite_yOrbToGlobalProjOfField M 𝔫 D o

theorem yTrueToProjOfField_toSpecCoeff :
    yTrueToProjOfField M 𝔫 D ≫
        Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      yTrueBaseOfField M 𝔫 D := by
  apply Sigma.hom_ext; intro o
  dsimp only [yTrueToProjOfField, yTrueBaseOfField]
  rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]
  apply Sigma.hom_ext; intro q
  rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app,
    yOrbToGlobalProjOfField_toSpecCoeff]

/-- Global `G`-action on `yTrueOfField`. -/
def yTrueActOfField : TrueCoverGroup M 𝔫 →* Aut (yTrueOfField M 𝔫 D) :=
  orbitFiberProdCoprodAction (p := trueProj M 𝔫) (yOrbTwistedActionOfField M 𝔫 D)

theorem yTrueActOfField_over (g : TrueCoverGroup M 𝔫) :
    (yTrueActOfField M 𝔫 D g).asIso.hom ≫ yTrueBaseOfField M 𝔫 D = yTrueBaseOfField M 𝔫 D :=
  orbitFiberProdCoprodAction_over
    (fun o ↦ Sigma.desc fun _ : OrbitQ 𝔫 ↦ yOrbBaseOfField M 𝔫 (orbitBaseClass 𝔫 o) (D o))
    (yOrbTwistedActionOfField M 𝔫 D) (yOrbTwistedActionOfField_over M 𝔫 D) g

end TrueGlobalOfField

section TrueGlobal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)

/-! ### Generic torsion family `T` (untwisted `K(U'_{c₀, T})`) -/

section UntwistedFam

variable (T : TorsFam P 𝔫)

/-- Per-orbit equal-weight finite map `Y_orb(c_o, T) ⟶ Proj M.OGlob[X_{MuNGlobalCoord}]`. -/
abbrev yOrbToGlobalProj (o : OrbitIndex 𝔫) :=
  yOrbToGlobalProjOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o

theorem isFinite_yOrbToGlobalProj (o : OrbitIndex 𝔫) : IsFinite (yOrbToGlobalProj M 𝔫 T o) :=
  isFinite_yOrbToGlobalProjOfField M 𝔫 _ o

theorem yOrbToGlobalProj_toSpecCoeff (o : OrbitIndex 𝔫) :
    yOrbToGlobalProj M 𝔫 T o ≫ Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      yOrbBase M 𝔫 (orbitBaseClass 𝔫 o) T :=
  yOrbToGlobalProjOfField_toSpecCoeff M 𝔫 _ o

abbrev yOrbCosetAlignAut (o : OrbitIndex 𝔫) :=
  yOrbCosetAlignAutOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o

abbrev yOrbTwistedAction (o : OrbitIndex 𝔫) :=
  yOrbTwistedActionOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o

theorem yOrbTwistedAction_over (o : OrbitIndex 𝔫)
    (x : TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o))) :
    (yOrbTwistedAction M 𝔫 T o x).asIso.hom ≫
        Sigma.desc (fun _ : OrbitQ 𝔫 ↦ yOrbBase M 𝔫 (orbitBaseClass 𝔫 o) T) =
      Sigma.desc (fun _ : OrbitQ 𝔫 ↦ yOrbBase M 𝔫 (orbitBaseClass 𝔫 o) T) :=
  yOrbTwistedActionOfField_over M 𝔫 _ o x

abbrev yTrueComp (o : OrbitIndex 𝔫) : Scheme.{0} :=
  yTrueCompOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o

abbrev yTrue : Scheme.{0} :=
  yTrueOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)

abbrev yTrueι (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yOrb M 𝔫 (orbitBaseClass 𝔫 o) T ⟶ yTrue M 𝔫 T :=
  yTrueιOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T) o q

instance isOpenImmersion_yTrueι (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsOpenImmersion (yTrueι M 𝔫 T o q) :=
  isOpenImmersion_yTrueιOfField M 𝔫 _ o q

abbrev yTrueBase : yTrue M 𝔫 T ⟶ Spec (.of M.OGlob) :=
  yTrueBaseOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)

theorem yTrueι_base (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueι M 𝔫 T o q ≫ yTrueBase M 𝔫 T = yOrbBase M 𝔫 (orbitBaseClass 𝔫 o) T :=
  yTrueιOfField_base M 𝔫 _ o q

abbrev yTrueToProj : yTrue M 𝔫 T ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) :=
  yTrueToProjOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)

theorem yTrueι_toProj (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueι M 𝔫 T o q ≫ yTrueToProj M 𝔫 T = yOrbToGlobalProj M 𝔫 T o :=
  yTrueιOfField_toProj M 𝔫 _ o q

theorem isFinite_yTrueToProj : IsFinite (yTrueToProj M 𝔫 T) :=
  isFinite_yTrueToProjOfField M 𝔫 _

theorem yTrueToProj_toSpecCoeff :
    yTrueToProj M 𝔫 T ≫ Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      yTrueBase M 𝔫 T :=
  yTrueToProjOfField_toSpecCoeff M 𝔫 _

abbrev yTrueAct : TrueCoverGroup M 𝔫 →* Aut (yTrue M 𝔫 T) :=
  yTrueActOfField M 𝔫 (fun o' ↦ orbitFieldDataOfFam M 𝔫 (orbitBaseClass 𝔫 o') T)

theorem yTrueAct_over (g : TrueCoverGroup M 𝔫) :
    (yTrueAct M 𝔫 T g).asIso.hom ≫ yTrueBase M 𝔫 T = yTrueBase M 𝔫 T :=
  yTrueActOfField_over M 𝔫 _ g

end UntwistedFam

/-! ### Twisted `μ`-model global cover `Y'_true^μ := ∐_o ∐_q Y_orb^μ(c_o)` -/

/-- Family of twisted `μ`-model `OrbitFieldData` across all orbit indices `o : OrbitIndex 𝔫`. -/
abbrev orbitFieldFamμ (o : OrbitIndex 𝔫) : OrbitFieldData M 𝔫 (orbitBaseClass 𝔫 o) :=
  orbitFieldDataμ M 𝔫 (orbitBaseClass 𝔫 o)

abbrev yOrbToGlobalProjμ (o : OrbitIndex 𝔫) :=
  yOrbToGlobalProjOfField M 𝔫 (orbitFieldFamμ M 𝔫) o

abbrev yOrbCosetAlignAutμ (o : OrbitIndex 𝔫) :=
  yOrbCosetAlignAutOfField M 𝔫 (orbitFieldFamμ M 𝔫) o

abbrev yOrbTwistedActionμ (o : OrbitIndex 𝔫) :=
  yOrbTwistedActionOfField M 𝔫 (orbitFieldFamμ M 𝔫) o

abbrev yTrueCompμ (o : OrbitIndex 𝔫) : Scheme.{0} :=
  yTrueCompOfField M 𝔫 (orbitFieldFamμ M 𝔫) o

/-- **Global twisted `μ`-model cover** `Y'_true^μ := ∐_o ∐_q Y_orb^μ(c_o)` over `Spec M.OGlob`. -/
abbrev yTrueμ : Scheme.{0} := yTrueOfField M 𝔫 (orbitFieldFamμ M 𝔫)

abbrev yTrueιμ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yOrbμ M 𝔫 (orbitBaseClass 𝔫 o) ⟶ yTrueμ M 𝔫 :=
  yTrueιOfField M 𝔫 (orbitFieldFamμ M 𝔫) o q

instance isOpenImmersion_yTrueιμ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsOpenImmersion (yTrueιμ M 𝔫 o q) :=
  isOpenImmersion_yTrueιOfField M 𝔫 (orbitFieldFamμ M 𝔫) o q

abbrev yTrueBaseμ : yTrueμ M 𝔫 ⟶ Spec (.of M.OGlob) :=
  yTrueBaseOfField M 𝔫 (orbitFieldFamμ M 𝔫)

theorem yTrueιμ_base (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueιμ M 𝔫 o q ≫ yTrueBaseμ M 𝔫 = yOrbBaseμ M 𝔫 (orbitBaseClass 𝔫 o) :=
  yTrueιOfField_base M 𝔫 (orbitFieldFamμ M 𝔫) o q

abbrev yTrueToProjμ : yTrueμ M 𝔫 ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) :=
  yTrueToProjOfField M 𝔫 (orbitFieldFamμ M 𝔫)

theorem yTrueιμ_toProj (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueιμ M 𝔫 o q ≫ yTrueToProjμ M 𝔫 = yOrbToGlobalProjμ M 𝔫 o :=
  yTrueιOfField_toProj M 𝔫 (orbitFieldFamμ M 𝔫) o q

theorem isFinite_yTrueToProjμ : IsFinite (yTrueToProjμ M 𝔫) :=
  isFinite_yTrueToProjOfField M 𝔫 (orbitFieldFamμ M 𝔫)

theorem yTrueToProjμ_toSpecCoeff :
    yTrueToProjμ M 𝔫 ≫ Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      yTrueBaseμ M 𝔫 :=
  yTrueToProjOfField_toSpecCoeff M 𝔫 (orbitFieldFamμ M 𝔫)

abbrev yTrueActμ : TrueCoverGroup M 𝔫 →* Aut (yTrueμ M 𝔫) :=
  yTrueActOfField M 𝔫 (orbitFieldFamμ M 𝔫)

theorem yTrueActμ_over (g : TrueCoverGroup M 𝔫) :
    (yTrueActμ M 𝔫 g).asIso.hom ≫ yTrueBaseμ M 𝔫 = yTrueBaseμ M 𝔫 :=
  yTrueActOfField_over M 𝔫 (orbitFieldFamμ M 𝔫) g

end TrueGlobal

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
