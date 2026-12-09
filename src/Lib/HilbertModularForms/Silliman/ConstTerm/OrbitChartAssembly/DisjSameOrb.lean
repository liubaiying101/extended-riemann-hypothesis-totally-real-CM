module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
import Mathlib.Tactic.HaveI

/-!
# Same-Orbit Cusp Disjointness `hdisj_same_orb`

Derives `TrueOrbitCuspChartInput.hdisj_same_orb` from minimal separation inputs:
1. `disj_same_orb_of_separatingSection`: if `sec₁ (closedPoint _) = (chartOrb q₂).c`, a single
   section `a ∈ Γ(yOrbUnr U 𝔫 (orbIdx q₂), (chartOrb q₂).W)` with
   `sectionOpenEvalHom (chartOrb q₂) sec₁ hpt a ≠ (chartOrb q₂).evalHom a` separates `sec₁` from
   `(chartOrb q₂).section_`.
2. `disj_same_orb_of_complexSeparatingSection`: complex-valued separation under any embedding
   `φO : U.S.OUnr →+* ℂ` yields `disj_same_orb_of_separatingSection`.
3. `disj_same_orb_of_cuspOrbitInvariant`: separation from any `OrbitG0`-invariant cusp-orbit
   assignment on `(chartOrb q).section_` and its `yOrbUnrAct`-translates.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section DisjSameOrb

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma sectionOpenEvalHom_eq_evalHom_of_eq {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase)
    {sec : Spec (.of O) ⟶ Y} (heq : sec = D.section_)
    (hpt : sec (closedPoint O) = D.c) :
    sectionOpenEvalHom D sec hpt = D.evalHom := by
  have hspec : Spec.map (CommRingCat.ofHom (sectionOpenEvalHom D sec hpt)) ≫ D.hW.fromSpec =
      Spec.map (CommRingCat.ofHom D.evalHom) ≫ D.hW.fromSpec := by
    rw [specMap_sectionOpenEvalHom]
    exact heq
  exact CommRingCat.hom_ext_iff.mp (Spec.map_injective ((cancel_mono D.hW.fromSpec).mp hspec))

/-- Derives `hdisj_same_orb` from a separating local section on `(chartOrb q₂).W` whenever the
closed points agree (`sec₁ (closedPoint _) = (chartOrb q₂).c`). -/
theorem disj_same_orb_of_separatingSection (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q)))
    (hsep_eval : ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
      ∀ (ho : orbIdx q₁ = orbIdx q₂) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
        letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
        let sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx q₂) :=
          (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
            eqToHom (congrArg (yOrbUnr U 𝔫) ho)
        ∀ hpt : sec₁ (closedPoint U.S.OUnr) = (chartOrb q₂).c,
          ∃ a : Γ(yOrbUnr U 𝔫 (orbIdx q₂), (chartOrb q₂).W),
            sectionOpenEvalHom (chartOrb q₂) sec₁ hpt a ≠ (chartOrb q₂).evalHom a) :
    ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
      ∀ (ho : orbIdx q₁ = orbIdx q₂) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
        (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
            eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠ (chartOrb q₂).section_ := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  intro q₁ q₂ hne ho h heq
  have hpt : ((chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
        eqToHom (congrArg (yOrbUnr U 𝔫) ho)) (closedPoint U.S.OUnr) = (chartOrb q₂).c := by
    rw [heq]; exact (chartOrb q₂).section_closedPoint
  obtain ⟨a, ha⟩ := hsep_eval q₁ q₂ hne ho h hpt
  exact ha (RingHom.congr_fun (sectionOpenEvalHom_eq_evalHom_of_eq (chartOrb q₂) heq hpt) a)

/-- Derives `hdisj_same_orb` from complex-valued separation under any ring hom
`φO : U.S.OUnr →+* ℂ`. -/
theorem disj_same_orb_of_complexSeparatingSection (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q)))
    (hsep_ℂ : ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
      ∀ (ho : orbIdx q₁ = orbIdx q₂) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
        letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
        let sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx q₂) :=
          (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
            eqToHom (congrArg (yOrbUnr U 𝔫) ho)
        ∀ hpt : sec₁ (closedPoint U.S.OUnr) = (chartOrb q₂).c,
          ∃ (φO : U.S.OUnr →+* ℂ) (a : Γ(yOrbUnr U 𝔫 (orbIdx q₂), (chartOrb q₂).W)),
            φO (sectionOpenEvalHom (chartOrb q₂) sec₁ hpt a) ≠ φO ((chartOrb q₂).evalHom a)) :
    ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
      ∀ (ho : orbIdx q₁ = orbIdx q₂) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
        (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
            eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠ (chartOrb q₂).section_ := by
  refine disj_same_orb_of_separatingSection U 𝔫 orbIdx chartOrb fun q₁ q₂ hne ho h hpt ↦ ?_
  obtain ⟨φO, a, ha⟩ := hsep_ℂ q₁ q₂ hne ho h hpt
  exact ⟨a, fun heq ↦ ha (congrArg φO heq)⟩

/-- Derives `hdisj_same_orb` from an `OrbitG0`-invariant `cuspDiaSetoid`-orbit label on
`yOrbUnr` sections. -/
theorem disj_same_orb_of_cuspOrbitInvariant (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q)))
    (orbInv : ∀ o : OrbitIndex 𝔫, (Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 o) →
      Quotient (cuspDiaSetoid p 𝔫))
    (horb_self : ∀ q, orbInv (orbIdx q) (chartOrb q).section_ = q)
    (horb_act : ∀ q (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q))),
      orbInv (orbIdx q) ((chartOrb q).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q) h).asIso.hom) =
        orbInv (orbIdx q) (chartOrb q).section_) :
    ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
      ∀ (ho : orbIdx q₁ = orbIdx q₂) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
        (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
            eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠ (chartOrb q₂).section_ := by
  intro q₁ q₂ hne ho h heq
  have h1 : orbInv (orbIdx q₂) ((chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
      eqToHom (congrArg (yOrbUnr U 𝔫) ho)) = q₁ := by
    suffices H : ∀ (o₂ : OrbitIndex 𝔫) (ho' : orbIdx q₁ = o₂),
        orbInv o₂ ((chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
          eqToHom (congrArg (yOrbUnr U 𝔫) ho')) = q₁ from
      H (orbIdx q₂) ho
    intro o₂ ho'; cases ho'
    rw [eqToHom_refl, Category.comp_id, horb_act, horb_self]
  rw [heq, horb_self] at h1
  exact hne h1.symm

end DisjSameOrb

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
