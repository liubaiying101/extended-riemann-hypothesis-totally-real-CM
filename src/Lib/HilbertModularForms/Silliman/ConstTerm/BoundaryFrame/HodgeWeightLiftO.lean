module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeLinPowerIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.PureDeckCounit
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Equivariant Weight-`(2(mq+r)+1)` Hodge Section Lift `liftSectionToHodgePowO`

Constructs the canonical `L.E.O'`-linear lifting map on global sections over `U' ⊆ L.Y'`:
```
Γ(Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r, ⊤) →ₗ[L.E.O'] Γ(H.ω^{⊗ (2 * (H.m * q + r) + 1)}, ⊤)
```
and proves:
1. `counitℰ_O_equiv`: intertwines `H.ρℰ_O r (L.eDia ⟦g⟧)` with `H.linω.tensorPow (2 * r + 1)`.
2. `liftSectionToHodgePowO_diamond` & `liftSectionToHodgePowO_H1_inv`: intertwines
   `sectionsAction ⊤ (tensorLeftAction (Q.ℒ_even^{⊗ q}) (H.ρℰ_O r)) (L.eDia ⟦g⟧)` with
   `linSectionsAct (H.linω.tensorPow (2 * (H.m * q + r) + 1)) g` (hence fixes all `h ∈ L.H₁`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- Projection morphism `jπ : H.U' ⟶ quotient L.σY'`. -/
def hodgeOpenProj (H : S7HodgeSheafOData L Q) : H.U'.toScheme ⟶ quotient L.σY' :=
  H.U'.ι ≫ projection L.σY' Q.hσ

lemma hodgeOpenProj_inv (H : S7HodgeSheafOData L Q) (g : L.G) :
    (restrictAction L.σY' H.hU'_inv g).asIso.hom ≫ hodgeOpenProj H = hodgeOpenProj H := by
  dsimp only [hodgeOpenProj]
  rw [restrictAction_hom_ι_assoc L.σY' H.hU'_inv g, asIso_hom_projection Q.hσ g]

lemma hodgeOpenProj_over (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY') :
    hodgeOpenProj H ≫ Q.sBase = H.U'.ι ≫ L.sY' := by
  dsimp only [hodgeOpenProj]
  rw [Category.assoc, hπ_over]

/-- Comparison isomorphism `H.ℳ_O k ≅ (pushforward (hodgeOpenProj H)).obj (H.ω^{⊗ k})`. -/
def hodgePushforwardCompIso (H : S7HodgeSheafOData L Q) (k : ℕ) :
    H.ℳ_O k ≅ (Scheme.Modules.pushforward (hodgeOpenProj H)).obj (TauCeti.tensorPow H.ω k).obj :=
  (Scheme.Modules.pushforwardComp H.U'.ι (projection L.σY' Q.hσ)).app (TauCeti.tensorPow H.ω k).obj

/-- Canonical counit morphism `jπ^* (H.ℰ_O r) ⟶ H.ω^{⊗ (2 * r + 1)}` on `H.U'`. -/
def counitℰ_O (H : S7HodgeSheafOData L Q) (r : Fin H.m) :
    (Scheme.Modules.pullback (hodgeOpenProj H)).obj (H.ℰ_O r) ⟶
      (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj :=
  (Scheme.Modules.pullback (hodgeOpenProj H)).map
      (H.ℰ_O_incl r ≫ (hodgePushforwardCompIso H (2 * r.1 + 1)).hom) ≫
    (Scheme.Modules.pullbackPushforwardAdjunction (hodgeOpenProj H)).counit.app
      (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj

/-- `counitℰ_O H r` intertwines the residual diamond action `H.ρℰ_O r (L.eDia ⟦g⟧)` with
`H.linω.tensorPow (2 * r + 1)` on `H.U'`. -/
lemma counitℰ_O_equiv (H : S7HodgeSheafOData L Q) (r : Fin H.m) (g : L.G) :
    (Scheme.Modules.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).map (counitℰ_O H r) ≫
        (H.linω.tensorPow (2 * r.1 + 1)).β g =
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
          (hodgeOpenProj_inv H) (H.ℰ_O r)).β g ≫
        (Scheme.Modules.pullback (hodgeOpenProj H)).map
          ((H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom) ≫
        counitℰ_O H r := by
  set jπ := hodgeOpenProj H
  set σU' := restrictAction L.σY' H.hU'_inv
  set eC := hodgePushforwardCompIso H (2 * r.1 + 1)
  have hρℰ_incl : (H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom ≫ H.ℰ_O_incl r =
      H.ℰ_O_incl r ≫ (H.ρℳ_O (2 * r.1 + 1) g).asHom := by
    let _ : (H.ℳ_O (2 * r.1 + 1)).IsQuasicoherent :=
      (H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)).1
    have hsymm : L.eDia.symm (L.eDia (QuotientGroup.mk g)) = QuotientGroup.mk g :=
      L.eDia.symm_apply_apply _
    change (residualQuotientSheafAction L.H₁ (H.ℳ_O (2 * r.1 + 1)) (H.ρℳ_O (2 * r.1 + 1))
        (L.eDia.symm (L.eDia (QuotientGroup.mk g)))).asHom ≫
        isotypicSheafIncl L.H₁ 1 (H.ℳ_O (2 * r.1 + 1)) ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype) = _
    rw [hsymm]
    exact residualQuotientSheafAction_comp_incl L.H₁ (H.ℳ_O (2 * r.1 + 1)) (H.ρℳ_O (2 * r.1 + 1)) g
  have hρℳ_eC : (H.ρℳ_O (2 * r.1 + 1) g).asHom ≫ eC.hom =
      eC.hom ≫ ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ (hodgeOpenProj_inv H) g).asHom := by
    change (eC.hom ≫ ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ (hodgeOpenProj_inv H) g).asHom ≫
        eC.inv) ≫ eC.hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hmap_eq : (H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom ≫ H.ℰ_O_incl r ≫ eC.hom =
      (H.ℰ_O_incl r ≫ eC.hom) ≫
        ((H.linω.tensorPow (2 * r.1 + 1)).pushforwardAction jπ (hodgeOpenProj_inv H) g).asHom := by
    rw [← Category.assoc, hρℰ_incl, Category.assoc, hρℳ_eC, ← Category.assoc]
  have hpd := pushforwardAction_counit_pureDeck (H.linω.tensorPow (2 * r.1 + 1)) jπ
    (hodgeOpenProj_inv H) g
  have hnat := linearizationEquiv_pureDeck_map σU' jπ (hodgeOpenProj_inv H) (H.ℰ_O_incl r ≫ eC.hom) g
  dsimp only [counitℰ_O]
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hpd, ← Category.assoc, hnat]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc ((Scheme.Modules.pullback jπ).map (H.ℰ_O_incl r ≫ eC.hom)),
    ← CategoryTheory.Functor.map_comp, ← hmap_eq, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Lifting sheaf morphism
`jπ^* (Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r) ⟶ H.ω^{⊗ (2 * (H.m * q + r) + 1)}` on `H.U'`. -/
def liftToHodgePowMor (H : S7HodgeSheafOData L Q)
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (q : ℕ) (r : Fin H.m) :
    (Scheme.Modules.pullback (hodgeOpenProj H)).obj
        ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r) ⟶
      (TauCeti.tensorPow H.ω (2 * (H.m * q + r.1) + 1)).obj :=
  let φℒ : (Scheme.Modules.pullback (hodgeOpenProj H)).obj (TauCeti.tensorPow Q.ℒ_even q).obj ⟶
      (TauCeti.tensorPow H.ω (2 * H.m * q)).obj :=
    (pullbackTensorPowModIso (hodgeOpenProj H) Q.ℒ_even q).hom ≫
      (TauCeti.tensorPowMapIso eℒ q).hom.hom ≫
      (Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * H.m) q).inv.hom
  Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (hodgeOpenProj H))
      (TauCeti.tensorPow Q.ℒ_even q).obj (H.ℰ_O r) ≫
    (φℒ ⊗ₘ counitℰ_O H r) ≫
    (Rationality.HodgeFrame.tensorPowAddIso H.ω (2 * H.m * q) (2 * r.1 + 1)).inv.hom ≫
    (eqToIso (congrArg (fun k ↦ TauCeti.tensorPow H.ω k)
      (show 2 * H.m * q + (2 * r.1 + 1) = 2 * (H.m * q + r.1) + 1 by ring))).hom.hom

/-- Equivariance of `liftToHodgePowMor` under `g : L.G` whenever `eℒ` is `L.G`-equivariant. -/
lemma liftToHodgePowMor_equiv (H : S7HodgeSheafOData L Q)
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (heℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) Q.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom)
    (q : ℕ) (r : Fin H.m) (g : L.G) :
    (Scheme.Modules.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).map
          (liftToHodgePowMor H eℒ q r) ≫
        (H.linω.tensorPow (2 * (H.m * q + r.1) + 1)).β g =
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
          (hodgeOpenProj_inv H) ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r)).β g ≫
        (Scheme.Modules.pullback (hodgeOpenProj H)).map
          ((tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (H.ρℰ_O r)
            (L.eDia (QuotientGroup.mk g))).asHom) ≫
        liftToHodgePowMor H eℒ q r := by
  let φℒ : (Scheme.Modules.pullback (hodgeOpenProj H)).obj (TauCeti.tensorPow Q.ℒ_even q).obj ⟶
      (TauCeti.tensorPow H.ω (2 * H.m * q)).obj :=
    (pullbackTensorPowModIso (hodgeOpenProj H) Q.ℒ_even q).hom ≫
      (TauCeti.tensorPowMapIso eℒ q).hom.hom ≫
      (Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * H.m) q).inv.hom
  have hφℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) (TauCeti.tensorPow Q.ℒ_even q).obj)
      (H.linω.tensorPow (2 * H.m * q)) φℒ :=
    linearizationEquiv_comp
      (linearizationEquiv_pureDeck_tensorPow (restrictAction L.σY' H.hU'_inv)
        (hodgeOpenProj H) (hodgeOpenProj_inv H) Q.ℒ_even q)
      (linearizationEquiv_comp (linearizationEquiv_tensorPow eℒ heℒ q)
        (linearizationEquiv_inv
          ((SheafOfModules.isInvertible _).ι.mapIso
            (Rationality.HodgeFrame.tensorPowMulIso H.ω (2 * H.m) q))
          (linearizationEquiv_tensorPowMulIso H.linω (2 * H.m) q)))
  have hpost : LinearizationEquiv
      ((H.linω.tensorPow (2 * H.m * q)).tensor (H.linω.tensorPow (2 * r.1 + 1)))
      (H.linω.tensorPow (2 * (H.m * q + r.1) + 1))
      ((Rationality.HodgeFrame.tensorPowAddIso H.ω (2 * H.m * q) (2 * r.1 + 1)).inv.hom ≫
        (eqToIso (congrArg (fun k ↦ TauCeti.tensorPow H.ω k)
          (show 2 * H.m * q + (2 * r.1 + 1) = 2 * (H.m * q + r.1) + 1 by ring))).hom.hom) :=
    linearizationEquiv_comp
      (linearizationEquiv_inv
        ((SheafOfModules.isInvertible _).ι.mapIso
          (Rationality.HodgeFrame.tensorPowAddIso H.ω (2 * H.m * q) (2 * r.1 + 1)))
        (linearizationEquiv_tensorPowAddIso H.linω (2 * H.m * q) (2 * r.1 + 1)))
      (linearizationEquiv_eqToIso_tensorPow H.linω
        (show 2 * H.m * q + (2 * r.1 + 1) = 2 * (H.m * q + r.1) + 1 by ring))
  have hδ_nat : (Scheme.Modules.pullback (hodgeOpenProj H)).map
        ((tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (H.ρℰ_O r)
          (L.eDia (QuotientGroup.mk g))).asHom) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (hodgeOpenProj H))
          (TauCeti.tensorPow Q.ℒ_even q).obj (H.ℰ_O r) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (hodgeOpenProj H))
          (TauCeti.tensorPow Q.ℒ_even q).obj (H.ℰ_O r) ≫
        (𝟙 _ ⊗ₘ (Scheme.Modules.pullback (hodgeOpenProj H)).map
          ((H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom)) := by
    have h := (Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback (hodgeOpenProj H))
      (𝟙 (TauCeti.tensorPow Q.ℒ_even q).obj)
      ((H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom)).symm
    rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
    exact h
  have hδ_pd := pullback_δ_pureDeck_gen (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
    (hodgeOpenProj_inv H) (TauCeti.tensorPow Q.ℒ_even q).obj (H.ℰ_O r) g
  have hmid : (Scheme.Modules.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).map
          (φℒ ⊗ₘ counitℰ_O H r) ≫
        ((H.linω.tensorPow (2 * H.m * q)).tensor (H.linω.tensorPow (2 * r.1 + 1))).β g =
      ((pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
            (hodgeOpenProj_inv H) (TauCeti.tensorPow Q.ℒ_even q).obj).tensor
          (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
            (hodgeOpenProj_inv H) (H.ℰ_O r))).β g ≫
        (𝟙 _ ⊗ₘ (Scheme.Modules.pullback (hodgeOpenProj H)).map
          ((H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom)) ≫
        (φℒ ⊗ₘ counitℰ_O H r) := by
    change (Scheme.Modules.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).map
          (φℒ ⊗ₘ counitℰ_O H r) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom) _ _ ≫
        ((H.linω.tensorPow (2 * H.m * q)).β g ⊗ₘ (H.linω.tensorPow (2 * r.1 + 1)).β g) =
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom) _ _ ≫
        ((pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
            (hodgeOpenProj_inv H) (TauCeti.tensorPow Q.ℒ_even q).obj).β g ⊗ₘ
          (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
            (hodgeOpenProj_inv H) (H.ℰ_O r)).β g)) ≫
        (𝟙 _ ⊗ₘ (Scheme.Modules.pullback (hodgeOpenProj H)).map
          ((H.ρℰ_O r (L.eDia (QuotientGroup.mk g))).asHom)) ≫
        (φℒ ⊗ₘ counitℰ_O H r)
    rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural, Category.assoc,
      tensorHom_comp_tensorHom, hφℒ g, counitℰ_O_equiv H r g]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
  dsimp only [liftToHodgePowMor]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, hpost g, ← Category.assoc _ (φℒ ⊗ₘ _),
    ← Category.assoc ((Scheme.Modules.pullback _).map (φℒ ⊗ₘ _)), hmid,
    ← Category.assoc ((Scheme.Modules.pullback _).map (Functor.OplaxMonoidal.δ _ _ _)),
    ← Category.assoc ((Scheme.Modules.pullback _).map (Functor.OplaxMonoidal.δ _ _ _)), hδ_pd]
  simp only [Category.assoc]
  rw [← Category.assoc (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (hodgeOpenProj H)) _ _),
    ← hδ_nat]
  simp only [Category.assoc]

/-- Canonical `L.E.O'`-linear lifting map on global sections:
`Γ(Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r, ⊤) →ₗ[L.E.O'] Γ(H.ω^{⊗ (2 * (H.m * q + r) + 1)}, ⊤)`. -/
def liftSectionToHodgePowO (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (q : ℕ) (r : Fin H.m) :
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    letI : Module L.E.O' Γ((TauCeti.tensorPow H.ω (2 * (H.m * q + r.1) + 1)).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤) →ₗ[L.E.O']
      Γ((TauCeti.tensorPow H.ω (2 * (H.m * q + r.1) + 1)).obj, ⊤) :=
  letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  letI : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
  letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  letI : Module L.E.O' Γ((TauCeti.tensorPow H.ω (2 * (H.m * q + r.1) + 1)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  { toFun := fun s₀ ↦
      (liftToHodgePowMor H eℒ q r).app ⊤ ((hodgeOpenProj H).pullbackSections _ ⊤ s₀)
    map_add' := fun s₁ s₂ ↦
      (congrArg ((liftToHodgePowMor H eℒ q r).app ⊤) (map_add _ s₁ s₂)).trans (map_add _ _ _)
    map_smul' := fun a s₀ ↦ by
      have happ : (hodgeOpenProj H).appTop.hom
            (((quotient L.σY').baseRingToStructurePresheaf L.E.O').app (op ⊤) a) =
          ((H.U'.toScheme.baseRingToStructurePresheaf L.E.O').app (op ⊤)).hom a := by
        rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app_top]
        change (hodgeOpenProj H).appTop.hom (Scheme.Modules.baseRingToGlobalSections L.E.O' _ a) =
          Scheme.Modules.baseRingToGlobalSections L.E.O' _ a
        rw [Scheme.Modules.baseRingToGlobalSections_apply,
          Scheme.Modules.baseRingToGlobalSections_apply]
        have h1 := congrArg (fun f : H.U'.toScheme ⟶ Spec (.of L.E.O') ↦
          f.appTop ((Scheme.ΓSpecIso (.of L.E.O')).inv a)) (hodgeOpenProj_over H hπ_over)
        rw [Scheme.Hom.comp_appTop] at h1
        exact h1
      have hps := ((hodgeOpenProj H).pullbackSections
        ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r) ⊤).map_smulₛₗ
          (((quotient L.σY').baseRingToStructurePresheaf L.E.O').app (op ⊤) a) s₀
      have hsmul := (liftToHodgePowMor H eℒ q r).app_smul
        ((hodgeOpenProj H).appTop.hom
          (((quotient L.σY').baseRingToStructurePresheaf L.E.O').app (op ⊤) a))
        ((hodgeOpenProj H).pullbackSections _ ⊤ s₀)
      exact (congrArg ((liftToHodgePowMor H eℒ q r).app ⊤) hps).trans
        (hsmul.trans (congrArg (· • _) happ)) }

/-- **Diamond-action equivariance of `liftSectionToHodgePowO`:** for every `g : L.G`, lifting the
diamond-translated global section equals acting by `g` via `H.linω.tensorPow (2*(m*q+r)+1)`. -/
theorem liftSectionToHodgePowO_diamond (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (heℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) Q.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom)
    (q : ℕ) (r : Fin H.m) (g : L.G)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    liftSectionToHodgePowO H hπ_over eℒ q r
        (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (H.ρℰ_O r))
          (L.eDia (QuotientGroup.mk g)) s₀) =
      linSectionsAct (H.linω.tensorPow (2 * (H.m * q + r.1) + 1)) g
        (liftSectionToHodgePowO H hπ_over eℒ q r s₀) := by
  let jπ := hodgeOpenProj H
  let σU' := restrictAction L.σY' H.hU'_inv
  let ρ := tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (H.ρℰ_O r)
  let x := jπ.pullbackSections ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r) ⊤ s₀
  have h1 : linSectionsAct (H.linω.tensorPow (2 * (H.m * q + r.1) + 1)) g
        (liftSectionToHodgePowO H hπ_over eℒ q r s₀) =
      (((Scheme.Modules.pullback (σU' g⁻¹).asIso.hom).map (liftToHodgePowMor H eℒ q r) ≫
        (H.linω.tensorPow (2 * (H.m * q + r.1) + 1)).β g).app ⊤)
        ((σU' g⁻¹).asIso.hom.pullbackSections _ ⊤ x) :=
    congrArg (((H.linω.tensorPow (2 * (H.m * q + r.1) + 1)).β g).app ⊤)
      (Scheme.Hom.pullbackSections_naturality (σU' g⁻¹).asIso.hom _ ⊤
        (liftToHodgePowMor H eℒ q r) x).symm
  rw [h1, liftToHodgePowMor_equiv H eℒ heℒ q r g]
  have h2 : (((pureDeckLinearization σU' jπ (hodgeOpenProj_inv H)
        ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r)).β g).app ⊤)
      ((σU' g⁻¹).asIso.hom.pullbackSections _ ⊤ x) = x :=
    pureDeck_sectionsAct_pullbackSections σU' jπ (hodgeOpenProj_inv H) _ g s₀
  change (liftToHodgePowMor H eℒ q r).app ⊤
      (jπ.pullbackSections _ ⊤ (((ρ (L.eDia (QuotientGroup.mk g))).asHom).app ⊤ s₀)) =
    (liftToHodgePowMor H eℒ q r).app ⊤
      (((Scheme.Modules.pullback jπ).map (ρ (L.eDia (QuotientGroup.mk g))).asHom).app ⊤
        ((((pureDeckLinearization σU' jπ (hodgeOpenProj_inv H) _).β g).app ⊤)
          ((σU' g⁻¹).asIso.hom.pullbackSections _ ⊤ x)))
  rw [h2]
  exact congrArg ((liftToHodgePowMor H eℒ q r).app ⊤)
    (Scheme.Hom.pullbackSections_naturality jπ _ ⊤
      (ρ (L.eDia (QuotientGroup.mk g))).asHom s₀).symm

/-- **`L.H₁`-invariance of lifted Hodge sections:** every `h ∈ L.H₁` fixes
`liftSectionToHodgePowO H hπ_over eℒ q r s₀`. -/
theorem liftSectionToHodgePowO_H1_inv (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (heℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) Q.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom)
    (q : ℕ) (r : Fin H.m) (h : L.H₁)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    linSectionsAct (H.linω.tensorPow (2 * (H.m * q + r.1) + 1)) h.1
      (liftSectionToHodgePowO H hπ_over eℒ q r s₀) =
      liftSectionToHodgePowO H hπ_over eℒ q r s₀ := by
  rw [← liftSectionToHodgePowO_diamond H hπ_over eℒ heℒ q r h.1 s₀]
  have hmk : (QuotientGroup.mk h.1 : L.G ⧸ L.H₁) = 1 :=
    (QuotientGroup.eq_one_iff h.1).mpr h.2
  rw [hmk, map_one, map_one, one_apply_eq_self]

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
