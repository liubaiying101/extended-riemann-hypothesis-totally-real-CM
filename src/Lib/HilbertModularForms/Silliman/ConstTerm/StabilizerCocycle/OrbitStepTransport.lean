module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.HFracTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelSignCocycle
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleQExpCancel
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.AutRingNaturality
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Orbit-Step Punctured-Cusp Transport

1. `formalPuncturedCuspIsoOfRingEquiv_congr` and `formalPuncturedCuspIsoOfRingEquiv_refl`.
2. `puncturedSignUnit` and `ringHom_fixes_puncturedSignUnit`.
3. `orbitEmbeddedBundle`, `ι_cl_eq_ι_orb_comp_step`, and `transportTrivClFromOrbit`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section OrbitStepTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma formalPuncturedCuspIsoOfRingEquiv_congr
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (A : Type) [CommRing A]
    {σ₁ σ₂ : FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A ≃+* FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A}
    (hσ : σ₁ = σ₂) (hc₁ : ∀ x, FormalRingQ0Lat.constCoeffHom A (σ₁ x) = _)
    (hc₂ : ∀ x, FormalRingQ0Lat.constCoeffHom A (σ₂ x) = _) :
    formalPuncturedCuspIsoOfRingEquiv A σ₁ hc₁ = formalPuncturedCuspIsoOfRingEquiv A σ₂ hc₂ := by
  subst hσ; rfl

lemma formalPuncturedCuspIsoOfRingEquiv_refl
    {L : Submodule ℤ F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (A : Type) [CommRing A] :
    formalPuncturedCuspIsoOfRingEquiv A
      (RingEquiv.refl (FormalRingQ0Lat L M hL U hU hUL A)) (fun _ ↦ rfl) = 𝟙 _ := by
  apply (cancel_mono (formalPuncturedCusp _ _).ι).mp
  rw [Category.id_comp]
  refine (formalPuncturedCuspIsoOfRingEquiv_comp_ι A
    (RingEquiv.refl (FormalRingQ0Lat L M hL U hU hUL A)) (fun _ ↦ rfl)).trans ?_
  have h1 : CommRingCat.ofHom (RingEquiv.refl (FormalRingQ0Lat L M hL U hU hUL A)).toRingHom =
      𝟙 (CommRingCat.of (FormalRingQ0Lat L M hL U hU hUL A)) := rfl
  rw [h1, Spec.map_id, Category.comp_id]

/-- Unit embedding of `cuspDiaRaySign` into `Γ((formalPuncturedCusp T augIdeal).toScheme, ⊤)ˣ`. -/
def puncturedSignUnit
    {L : Submodule ℤ F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (O : Type) [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    Γ((formalPuncturedCusp (FormalRingQ0Lat L M hL U hU hUL O)
      (FormalRingQ0Lat.augIdeal O)).toScheme, ⊤)ˣ :=
  Units.map ((puncturedCuspGlobalRingHom (FormalRingQ0Lat L M hL U hU hUL O)
      (FormalRingQ0Lat.augIdeal O)).comp (FormalRingQ0Lat.constHom O)).toMonoidHom
    (cuspDiaRaySignUnit (O := O) p k d c)

lemma ringHom_fixes_puncturedSignUnit
    {L : Submodule ℤ F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (O : Type) [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫)
    (φ : Γ((formalPuncturedCusp (FormalRingQ0Lat L M hL U hU hUL O)
        (FormalRingQ0Lat.augIdeal O)).toScheme, ⊤) →+*
      Γ((formalPuncturedCusp (FormalRingQ0Lat L M hL U hU hUL O)
        (FormalRingQ0Lat.augIdeal O)).toScheme, ⊤)) :
    φ (puncturedSignUnit (L := L) (M := M) (hL := hL) (U := U) (hU := hU) (hUL := hUL)
        O p k d c : _) =
      (puncturedSignUnit (L := L) (M := M) (hL := hL) (U := U) (hU := hU) (hUL := hUL)
        O p k d c : _) := by
  change φ (puncturedCuspGlobalRingHom _ _ (FormalRingQ0Lat.constHom O (cuspDiaRaySign p k d c))) =
    puncturedCuspGlobalRingHom _ _ (FormalRingQ0Lat.constHom O (cuspDiaRaySign p k d c))
  dsimp only [cuspDiaRaySign, cuspDiaBorelSign, borelSign]
  split_ifs <;> simp

/-- Bundle on `chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)`. -/
abbrev orbitEmbeddedBundle {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    CompletedStalkHFracBundle
      (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q)
  completedStalkHFracBundle_ofOpenImmersion (OC.chartOrb q) (B_orb q)
    (yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q)) (yTrueUnrι_base U 𝔫 (OC.orbIdx q) (OC.compQ q))

private lemma ι_ofOpenImmersion_aut_eq {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} {H : S7HodgeSheafOData L Q}
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (D_q : FormalCuspChartData (F := F) L.E.O' L.sY')
    (B_q : CompletedStalkHFracBundle D_q) (s : L.G)
    {D_c : FormalCuspChartData (F := F) L.E.O' L.sY'}
    (hD : D_c = chartOfOpenImmersion D_q (L.σY' s).asIso.hom (L.hσY'_over s))
    {B_c : CompletedStalkHFracBundle D_c}
    (hB : HEq B_c (completedStalkHFracBundle_ofOpenImmersion D_q B_q
      (L.σY' s).asIso.hom (L.hσY'_over s)))
    (ι_q : (formalPuncturedCusp D_q.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_q : ι_q ≫ H.U'.ι = (formalPuncturedCusp D_q.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (B_q.e_cl.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk D_q.c) _))) ≫ L.Y'.fromSpecStalk D_q.c)
    (ι_c : (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_c : ι_c ≫ H.U'.ι = (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (B_c.e_cl.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk D_c.c) _))) ≫ L.Y'.fromSpecStalk D_c.c) :
    HEq ι_c (ι_q ≫ (restrictAction L.σY' H.hU'_inv s⁻¹⁻¹).asIso.hom) := by
  subst hD; cases hB
  apply heq_of_eq
  let D₂ := chartOfOpenImmersion D_q (L.σY' s).asIso.hom (L.hσY'_over s)
  let B₂ := completedStalkHFracBundle_ofOpenImmersion D_q B_q (L.σY' s).asIso.hom (L.hσY'_over s)
  have hzc : D₂.c = (L.σY' s).asIso.hom D_q.c := chartOfOpenImmersion_c D_q _ (L.hσY'_over s)
  have hz' : (L.σY' s⁻¹⁻¹).asIso.hom D_q.c = D₂.c := by rw [inv_inv]; exact hzc.symm
  have hσ_refl : formalCuspRingEquivOfAut (L.σY' s⁻¹⁻¹).asIso.hom hz' B_q.e_cl B₂.e_cl =
      RingEquiv.refl _ :=
    (formalCuspRingEquivOfAut_congr (congrArg (fun x ↦ (L.σY' x).asIso.hom) (inv_inv s))
      hz' hzc.symm B_q.e_cl B₂.e_cl).trans
      (formalCuspRingEquivOfAut_transport_eq_refl (L.σY' s).asIso.hom hzc hzc.symm B_q.e_cl)
  have hconst : ∀ x, FormalRingQ0Lat.constCoeffHom L.E.O'
      (formalCuspRingEquivOfAut (L.σY' s⁻¹⁻¹).asIso.hom hz' B_q.e_cl B₂.e_cl x) =
      FormalRingQ0Lat.constCoeffHom L.E.O' x := fun x ↦ by rw [hσ_refl]; rfl
  have hcomp := formalPuncturedCuspIsoOfAut_comp_ι H s⁻¹ hz' L.E.O'
    B_q.e_cl B₂.e_cl hconst ι_q ι_c hι_q hι_c
  have hrefl : formalPuncturedCuspIsoOfRingEquiv L.E.O'
      (formalCuspRingEquivOfAut (L.σY' s⁻¹⁻¹).asIso.hom hz' B_q.e_cl B₂.e_cl) hconst = 𝟙 _ :=
    (formalPuncturedCuspIsoOfRingEquiv_congr L.E.O' hσ_refl hconst (fun _ ↦ rfl)).trans
      (formalPuncturedCuspIsoOfRingEquiv_refl (L := D₂.L) (M := D₂.M_hi) (hL := D₂.hL)
        (U := D₂.U) (hU := D₂.hU) (hUL := D₂.hUL) L.E.O')
  exact (Category.id_comp ι_c).symm.trans ((congrArg (· ≫ ι_c) hrefl.symm).trans hcomp)

/-- Transported closed-point punctured-cusp morphism `ι_cl c` equals `ι_orb ⟦c⟧ ≫ σU (cuspStepG c)`. -/
lemma ι_cl_eq_ι_orb_comp_step {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (c : CuspPUnramFin p 𝔫)
    (ι_q : (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_q : ι_q ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      ((orbitEmbeddedBundle OC B_orb ⟦c⟧).e_cl.toRingHom.comp
        (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
          (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧)).c) _))) ≫
      (levelCoverTrue U 𝔫).Y'.fromSpecStalk
        (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧)).c)
    (ι_c : (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_c : ι_c ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      ((completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl.toRingHom.comp
        (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _))) ≫
      (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c) :
    ι_c = ι_q ≫ (restrictAction (levelCoverTrue U 𝔫).σY' H.hU'_inv
      (OC.cuspStepG c)⁻¹⁻¹).asIso.hom := by
  let : IsAdicComplete (maximalIdeal (levelCoverTrue U 𝔫).E.O') (levelCoverTrue U 𝔫).E.O' :=
    U.S.isAdicComplete_oUnr
  exact eq_of_heq (ι_ofOpenImmersion_aut_eq
    (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧))
    (orbitEmbeddedBundle OC B_orb ⟦c⟧) (OC.cuspStepG c) rfl (HEq.refl _) ι_q hι_q ι_c hι_c)

/-- Transports a per-orbit weight-1 trivialization `triv_orb ⟦c⟧` to `triv_cl c` along
`(OC.cuspStepG c)⁻¹`, twisted by `cuspDiaRaySignUnit p 1 (cuspStepRay p c) (Quotient.out ⟦c⟧)`. -/
def transportTrivClFromOrbit {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (formalPuncturedCusp (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme)
    (triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (InvertibleSheaf.pullback (ι_orb q)).obj H.ω ≅ InvertibleSheaf.trivial _)
    (ι_cl : ∀ c : CuspPUnramFin p 𝔫,
      (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme)
    (hstep_ι : ∀ c : CuspPUnramFin p 𝔫,
      ι_cl c = ι_orb ⟦c⟧ ≫ (restrictAction (levelCoverTrue U 𝔫).σY' H.hU'_inv
        (OC.cuspStepG c)⁻¹⁻¹).asIso.hom)
    (c : CuspPUnramFin p 𝔫) :
    (InvertibleSheaf.pullback (ι_cl c)).obj H.ω ≅ InvertibleSheaf.trivial _ :=
  transportTriv H.linω (OC.cuspStepG c)⁻¹ (ι_orb ⟦c⟧) (ι_cl c) (hstep_ι c) (triv_orb ⟦c⟧)
    (puncturedSignUnit (L := (OC.chart c).L) (M := (OC.chart c).M_hi)
      (hL := (OC.chart c).hL) (U := (OC.chart c).U) (hU := (OC.chart c).hU)
      (hUL := (OC.chart c).hUL) (levelCoverTrue U 𝔫).E.O' p 1
      (cuspStepRay p c) (Quotient.out (s := cuspDiaSetoid p 𝔫) ⟦c⟧))

end OrbitStepTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
