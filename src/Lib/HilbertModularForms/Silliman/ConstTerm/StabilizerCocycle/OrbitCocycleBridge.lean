module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitStepTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitGroup
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.AutRingNaturality
import Mathlib.Tactic.Group

/-!
# Closed-Point Cocycle Reduction to Orbit Stabilizers

1. `cocycle_step_same_orbit_wt1`: single diamond step `D₁ → D₂` transported from `D_q`.
2. `hcocycle_dia_cl_of_orbit_stab`: reduces all-cusp weight-`k` `hcocycle_dia_cl` to the per-orbit
   weight-1 stabilizer cocycle.
3. `hcocycle_stab_cl_of_dia_cl`: deduces `hcocycle_stab_cl` from `hcocycle_dia_cl` at `𝔞 = 1`.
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

section StepTransportAndReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma transportTriv_heq_rfl {U' Z : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (s : G)
    (ι₀ ι₁ : Z ⟶ U') (h₁ : ι₁ = ι₀ ≫ (σU s⁻¹).asIso.hom)
    (t₀ : (InvertibleSheaf.pullback ι₀).obj ω ≅ InvertibleSheaf.trivial Z) (u : Γ(Z, ⊤)ˣ) :
    HEq (transportTriv lin s ι₀ ι₁ h₁ t₀ u) (transportTriv lin s ι₀ _ rfl t₀ u) := by
  subst h₁; rfl

private lemma cocycle_step_algebra {U' Z : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj)
    (s₁ s₂ g : G) (ι₀ ι₁ ι₂ : Z ⟶ U')
    (hι₁ : ι₁ = ι₀ ≫ (σU s₁⁻¹⁻¹).asIso.hom) (hι₂ : ι₂ = ι₀ ≫ (σU s₂⁻¹⁻¹).asIso.hom)
    (τ τ_s : Z ⟶ Z) (hτ_eq : τ = τ_s)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (hτ_s₀ : τ_s ≫ ι₀ = ι₀ ≫ (σU (s₁⁻¹ * g * s₂)⁻¹).asIso.hom)
    (triv₀ : (InvertibleSheaf.pullback ι₀).obj ω ≅ InvertibleSheaf.trivial Z)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z)
    (u₁ u₂ : Γ(Z, ⊤)ˣ) (hu₁_inv : (u₁⁻¹ : Γ(Z, ⊤)ˣ).1 = u₁.1) (hu₂_fix : τ_s.appTop u₂.1 = u₂.1)
    (ht₁ : HEq triv₁ (transportTriv lin s₁⁻¹ ι₀ _ rfl triv₀ u₁))
    (ht₂ : HEq triv₂ (transportTriv lin s₂⁻¹ ι₀ _ rfl triv₀ u₂))
    {v : Γ(Z, ⊤)}
    (hstab : evalUnitEndTop
      (formalCuspCocycleEnd lin 1 (s₁⁻¹ * g * s₂) ι₀ ι₀ τ_s hτ_s₀ triv₀ triv₀) = v) :
    evalUnitEndTop (formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂) = u₁.1 * v * u₂.1 := by
  subst hτ_eq
  have ht₁' : triv₁ = transportTriv lin s₁⁻¹ ι₀ ι₁ hι₁ triv₀ u₁ :=
    eq_of_heq (ht₁.trans (transportTriv_heq_rfl lin s₁⁻¹ ι₀ ι₁ hι₁ triv₀ u₁).symm)
  have ht₂' : triv₂ = transportTriv lin s₂⁻¹ ι₀ ι₂ hι₂ triv₀ u₂ :=
    eq_of_heq (ht₂.trans (transportTriv_heq_rfl lin s₂⁻¹ ι₀ ι₂ hι₂ triv₀ u₂).symm)
  have hc₁ : evalUnitEndTop (formalCuspCocycleEnd lin 1 s₁⁻¹ ι₀ ι₁ (𝟙 _)
      ((Category.id_comp ι₁).trans hι₁) triv₀ triv₁) = u₁.1 := by
    rw [ht₁']; exact evalUnitEndTop_transportTriv lin s₁⁻¹ ι₀ ι₁ hι₁ triv₀ u₁
  have hc₂ : evalUnitEndTop (formalCuspCocycleEnd lin 1 s₂⁻¹ ι₀ ι₂ (𝟙 _)
      ((Category.id_comp ι₂).trans hι₂) triv₀ triv₂) = u₂.1 := by
    rw [ht₂']; exact evalUnitEndTop_transportTriv lin s₂⁻¹ ι₀ ι₂ hι₂ triv₀ u₂
  have hconj := evalUnitEndTop_formalCuspCocycleEnd_step_conj lin s₁ s₂ g ι₀ ι₁ ι₂
    hι₁ hι₂ τ hτ hτ_s₀ triv₀ triv₁ triv₂ u₁ u₂ hc₁ hc₂
  rw [hconj, hu₁_inv, hstab, hu₂_fix]

/-- Abstract helper discharging a single diamond step `D₁ → D₂` transported from equal orbit charts
`D_q₁ = D_q₂` along `s₁, s₂ : L.G`. -/
private lemma cocycle_step_same_orbit_wt1 {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} {H : S7HodgeSheafOData L Q}
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    {D_q₁ D_q₂ : FormalCuspChartData (F := F) L.E.O' L.sY'} (hDq : D_q₁ = D_q₂)
    {B_q₁ : CompletedStalkHFracBundle D_q₁} {B_q₂ : CompletedStalkHFracBundle D_q₂}
    (hBq : HEq B_q₁ B_q₂)
    {c₀₁ c₀₂ : CuspPUnramFin p 𝔫} (hc₀ : c₀₁ = c₀₂)
    {ι₀₁ : (formalPuncturedCusp D_q₁.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme}
    {ι₀₂ : (formalPuncturedCusp D_q₂.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme}
    (hι₀₀ : HEq ι₀₁ ι₀₂)
    (hι₀₁ : ι₀₁ ≫ H.U'.ι = (formalPuncturedCusp D_q₁.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
      Spec.map (CommRingCat.ofHom (B_q₁.e_cl.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk D_q₁.c) _))) ≫ L.Y'.fromSpecStalk D_q₁.c)
    {triv₀₁ : (InvertibleSheaf.pullback ι₀₁).obj H.ω ≅ InvertibleSheaf.trivial _}
    {triv₀₂ : (InvertibleSheaf.pullback ι₀₂).obj H.ω ≅ InvertibleSheaf.trivial _}
    (ht₀₀ : HEq triv₀₁ triv₀₂)
    (s₁ s₂ g : L.G) (d₁ d₂ : NarrowRayClassGroup 𝔫)
    {D₁ D₂ : FormalCuspChartData (F := F) L.E.O' L.sY'}
    (hD₁ : D₁ = chartOfOpenImmersion D_q₁ (L.σY' s₁).asIso.hom (L.hσY'_over s₁))
    (hD₂ : D₂ = chartOfOpenImmersion D_q₂ (L.σY' s₂).asIso.hom (L.hσY'_over s₂))
    {B₁ : CompletedStalkHFracBundle D₁} {B₂ : CompletedStalkHFracBundle D₂}
    (hB₁ : HEq B₁ (completedStalkHFracBundle_ofOpenImmersion D_q₁ B_q₁
      (L.σY' s₁).asIso.hom (L.hσY'_over s₁)))
    (hB₂ : HEq B₂ (completedStalkHFracBundle_ofOpenImmersion D_q₂ B_q₂
      (L.σY' s₂).asIso.hom (L.hσY'_over s₂)))
    (hzg : (L.σY' g⁻¹).asIso.hom D₁.c = D₂.c)
    (hfix_q : D_q₁.section_ ≫ (L.σY' (s₁⁻¹ * g * s₂)⁻¹).asIso.hom = D_q₁.section_)
    (ι₁ : (formalPuncturedCusp D₁.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp D₂.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι₁ : HEq ι₁ (ι₀₁ ≫ (restrictAction L.σY' H.hU'_inv s₁⁻¹⁻¹).asIso.hom))
    (hι₂ : HEq ι₂ (ι₀₂ ≫ (restrictAction L.σY' H.hU'_inv s₂⁻¹⁻¹).asIso.hom))
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (htriv₁ : HEq triv₁ (transportTriv H.linω s₁⁻¹ ι₀₁ _ rfl triv₀₁
      (puncturedSignUnit (L := D_q₁.L) (M := D_q₁.M_hi) (hL := D_q₁.hL) (U := D_q₁.U)
        (hU := D_q₁.hU) (hUL := D_q₁.hUL) L.E.O' p 1 d₁ c₀₁)))
    (htriv₂ : HEq triv₂ (transportTriv H.linω s₂⁻¹ ι₀₂ _ rfl triv₀₂
      (puncturedSignUnit (L := D_q₂.L) (M := D_q₂.M_hi) (hL := D_q₂.hL) (U := D_q₂.U)
        (hU := D_q₂.hU) (hUL := D_q₂.hUL) L.E.O' p 1 d₂ c₀₂)))
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom L.E.O'
      (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hzg B₁.e_cl B₂.e_cl x) =
      FormalRingQ0Lat.constCoeffHom L.E.O' x)
    (hτ : formalPuncturedCuspIsoOfRingEquiv L.E.O'
        (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hzg B₁.e_cl B₂.e_cl) hconst ≫ ι₂ =
      ι₁ ≫ (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom)
    (hstab : ∀ (hconst_s : ∀ x, FormalRingQ0Lat.constCoeffHom L.E.O'
        (formalCuspRingEquivOfAut (L.σY' (s₁⁻¹ * g * s₂)⁻¹).asIso.hom
          (orbClosedPt_act_eq D_q₁ hfix_q) B_q₁.e_cl B_q₁.e_cl x) =
        FormalRingQ0Lat.constCoeffHom L.E.O' x),
      evalUnitEndTop (formalCuspCocycleEnd H.linω 1 (s₁⁻¹ * g * s₂) ι₀₁ ι₀₁
        (formalPuncturedCuspIsoOfRingEquiv L.E.O' _ hconst_s)
        (formalPuncturedCuspIsoOfAut_comp_ι H (s₁⁻¹ * g * s₂) (orbClosedPt_act_eq D_q₁ hfix_q)
          L.E.O' B_q₁.e_cl B_q₁.e_cl hconst_s ι₀₁ ι₀₁ hι₀₁ hι₀₁) triv₀₁ triv₀₁) =
        puncturedCuspGlobalRingHom D_q₁.T (FormalRingQ0Lat.augIdeal L.E.O')
          (FormalRingQ0Lat.constHom L.E.O'
            (cuspDiaRaySign p 1 (L.eDia (QuotientGroup.mk (s₁⁻¹ * g * s₂))) c₀₁))) :
    evalUnitEndTop (formalCuspCocycleEnd H.linω 1 g ι₁ ι₂
        (formalPuncturedCuspIsoOfRingEquiv L.E.O' _ hconst) hτ triv₁ triv₂) =
      puncturedCuspGlobalRingHom D₁.T (FormalRingQ0Lat.augIdeal L.E.O')
        (FormalRingQ0Lat.constHom L.E.O'
          (cuspDiaRaySign p 1 d₁ c₀₁ *
            cuspDiaRaySign p 1 (L.eDia (QuotientGroup.mk (s₁⁻¹ * g * s₂))) c₀₁ *
            cuspDiaRaySign p 1 d₂ c₀₁)) := by
  subst hDq hc₀
  obtain rfl := eq_of_heq hBq
  obtain rfl := eq_of_heq hι₀₀
  obtain rfl := eq_of_heq ht₀₀
  subst hD₁ hD₂
  obtain rfl := eq_of_heq hB₁
  obtain rfl := eq_of_heq hB₂
  have hmul : ∀ a b : L.G, (L.σY' a).asIso.hom ≫ (L.σY' b).asIso.hom = (L.σY' (b * a)).asIso.hom :=
    fun a b ↦ by rw [map_mul, Aut.mul_asIso]; rfl
  have hsq : (L.σY' (s₁⁻¹ * g * s₂)⁻¹).asIso.hom ≫ (L.σY' s₂).asIso.hom =
      (L.σY' s₁).asIso.hom ≫ (L.σY' g⁻¹).asIso.hom := by
    rw [hmul, hmul]; congr 2; group
  have hσ_eq := formalCuspRingEquivOfAut_openImmersion
    (L.σY' s₁).asIso.hom (L.σY' s₂).asIso.hom (L.σY' (s₁⁻¹ * g * s₂)⁻¹).asIso.hom
    (L.σY' g⁻¹).asIso.hom hsq
    (chartOfOpenImmersion_c D_q₁ _ (L.hσY'_over s₁))
    (chartOfOpenImmersion_c D_q₁ _ (L.hσY'_over s₂))
    (orbClosedPt_act_eq D_q₁ hfix_q) hzg B_q₁.e_cl B_q₁.e_cl
  have hconst_s : ∀ x, FormalRingQ0Lat.constCoeffHom L.E.O'
      (formalCuspRingEquivOfAut (L.σY' (s₁⁻¹ * g * s₂)⁻¹).asIso.hom
        (orbClosedPt_act_eq D_q₁ hfix_q) B_q₁.e_cl B_q₁.e_cl x) =
      FormalRingQ0Lat.constCoeffHom L.E.O' x :=
    fun x ↦ by rw [← hσ_eq]; exact hconst x
  have hτ_eq := formalPuncturedCuspIsoOfRingEquiv_congr L.E.O' hσ_eq hconst hconst_s
  let u₁ := puncturedSignUnit (L := D_q₁.L) (M := D_q₁.M_hi) (hL := D_q₁.hL) (U := D_q₁.U)
    (hU := D_q₁.hU) (hUL := D_q₁.hUL) L.E.O' p 1 d₁ c₀₁
  let u₂ := puncturedSignUnit (L := D_q₁.L) (M := D_q₁.M_hi) (hL := D_q₁.hL) (U := D_q₁.U)
    (hU := D_q₁.hU) (hUL := D_q₁.hUL) L.E.O' p 1 d₂ c₀₁
  have halg := cocycle_step_algebra H.linω s₁ s₂ g ι₀₁ ι₁ ι₂
    (eq_of_heq hι₁) (eq_of_heq hι₂) _ _ hτ_eq hτ
    (formalPuncturedCuspIsoOfAut_comp_ι H (s₁⁻¹ * g * s₂) (orbClosedPt_act_eq D_q₁ hfix_q)
      L.E.O' B_q₁.e_cl B_q₁.e_cl hconst_s ι₀₁ ι₀₁ hι₀₁ hι₀₁)
    triv₀₁ triv₁ triv₂ u₁ u₂
    (by dsimp only [u₁, puncturedSignUnit]; rw [← map_inv]; rfl)
    (ringHom_fixes_puncturedSignUnit (L := D_q₁.L) (M := D_q₁.M_hi) (hL := D_q₁.hL)
      (U := D_q₁.U) (hU := D_q₁.hU) (hUL := D_q₁.hUL) L.E.O' p 1 d₂ c₀₁
      (formalPuncturedCuspIsoOfRingEquiv L.E.O' _ hconst_s).appTop.hom)
    htriv₁ htriv₂ (hstab hconst_s)
  exact halg.trans (by simp only [map_mul]; rfl)

/-- **All-cusp `hcocycle_dia_cl` from per-orbit weight-1 stabilizer cocycle.** -/
theorem hcocycle_dia_cl_of_orbit_stab
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (hstep : OC.cuspStepG = cuspStepG U 𝔫)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (formalPuncturedCusp (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      ι_orb q ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
        ((orbitEmbeddedBundle OC B_orb q).e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
            (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk
          (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c)
    (triv_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      (InvertibleSheaf.pullback (ι_orb q)).obj H.ω ≅ InvertibleSheaf.trivial _)
    (ι_cl : ∀ c : CuspPUnramFin p 𝔫,
      (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_cl : ∀ c : CuspPUnramFin p 𝔫,
      ι_cl c ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
        ((completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c)
    (hpos : HPosProp F p 𝔫)
    (hstab_orb : ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (g_s : (levelCoverTrue U 𝔫).G)
      (hfix_q : (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).section_ ≫
          ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom =
        (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).section_)
      (hconst_s : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom
          (orbClosedPt_act_eq _ hfix_q)
          (orbitEmbeddedBundle OC B_orb q).e_cl
          (orbitEmbeddedBundle OC B_orb q).e_cl x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
      evalUnitEndTop (formalCuspCocycleEnd H.linω 1 g_s (ι_orb q) (ι_orb q)
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' _ hconst_s)
        (formalPuncturedCuspIsoOfAut_comp_ι H g_s (orbClosedPt_act_eq _ hfix_q)
          (levelCoverTrue U 𝔫).E.O' _ _ hconst_s (ι_orb q) (ι_orb q) (hι_orb q) (hι_orb q))
        (triv_orb q) (triv_orb q)) =
        puncturedCuspGlobalRingHom _ _ (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
          (cuspDiaRaySign p 1 ((levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_s))
            (Quotient.out q))))
    (k : ℕ) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (g : (levelCoverTrue U 𝔫).G)
    (hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
      rayClassMk (narrowRayModulus 𝔫) 𝔞)
    (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart (cuspDiaAct p 𝔞 c)).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hsec_g)
        (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).e_cl
        (completedStalkHFracBundle_trueCover_of_orbit OC B_orb (cuspDiaAct p 𝔞 c)).e_cl x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x) :
    let hstep_ι := fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (ι_orb ⟦c₀⟧) (hι_orb ⟦c₀⟧)
      (ι_cl c₀) (hι_cl c₀)
    let triv_cl := transportTrivClFromOrbit OC ι_orb triv_orb ι_cl hstep_ι
    evalUnitEndTop (formalCuspCocycleEnd H.linω k g (ι_cl c) (ι_cl (cuspDiaAct p 𝔞 c))
      (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' _ hconst)
      (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspClosedPt_act_eq OC hsec_g)
        (levelCoverTrue U 𝔫).E.O' _ _ hconst (ι_cl c) (ι_cl (cuspDiaAct p 𝔞 c))
        (hι_cl c) (hι_cl (cuspDiaAct p 𝔞 c)))
      (triv_cl c) (triv_cl (cuspDiaAct p 𝔞 c))) =
      puncturedCuspGlobalRingHom _ _
        (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
          (cuspDiaBorelSign p (k : ℤ) 𝔞 c)) := by
  let : IsAdicComplete (maximalIdeal (levelCoverTrue U 𝔫).E.O') (levelCoverTrue U 𝔫).E.O' :=
    U.S.isAdicComplete_oUnr
  have hq : (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦cuspDiaAct p 𝔞 c⟧ := (cuspDiaAct_mk p 𝔞 c).symm
  have hfix_q := cuspStepConjG_fixes_orbitSec OC hq hsec_g
  have hstep_ι := fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (ι_orb ⟦c₀⟧) (hι_orb ⟦c₀⟧)
    (ι_cl c₀) (hι_cl c₀)
  dsimp only
  rw [evalUnitEndTop_formalCuspCocycleEnd_pow]
  have h1 := cocycle_step_same_orbit_wt1
    (congrArg (fun q ↦ chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)) hq)
    (hq.rec (motive := fun q _ ↦ HEq (orbitEmbeddedBundle OC B_orb ⟦c⟧)
      (orbitEmbeddedBundle OC B_orb q)) (HEq.refl _))
    (congrArg Quotient.out hq)
    (hq.rec (motive := fun q _ ↦ HEq (ι_orb ⟦c⟧) (ι_orb q)) (HEq.refl _))
    (hι_orb ⟦c⟧)
    (hq.rec (motive := fun q _ ↦ HEq (triv_orb ⟦c⟧) (triv_orb q)) (HEq.refl _))
    (OC.cuspStepG c) (OC.cuspStepG (cuspDiaAct p 𝔞 c)) g
    (cuspStepRay p c) (cuspStepRay p (cuspDiaAct p 𝔞 c))
    (D₁ := OC.chart c) (D₂ := OC.chart (cuspDiaAct p 𝔞 c)) rfl rfl
    (B₁ := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c)
    (B₂ := completedStalkHFracBundle_trueCover_of_orbit OC B_orb (cuspDiaAct p 𝔞 c))
    (HEq.refl _) (HEq.refl _)
    (cuspClosedPt_act_eq OC hsec_g) hfix_q (ι_cl c) (ι_cl (cuspDiaAct p 𝔞 c))
    (heq_of_eq (hstep_ι c)) (heq_of_eq (hstep_ι (cuspDiaAct p 𝔞 c)))
    (transportTrivClFromOrbit OC ι_orb triv_orb ι_cl hstep_ι c)
    (transportTrivClFromOrbit OC ι_orb triv_orb ι_cl hstep_ι (cuspDiaAct p 𝔞 c))
    (transportTriv_heq_rfl H.linω (OC.cuspStepG c)⁻¹ (ι_orb ⟦c⟧) (ι_cl c) (hstep_ι c)
      (triv_orb ⟦c⟧) (puncturedSignUnit (L := (OC.chart c).L) (M := (OC.chart c).M_hi)
        (hL := (OC.chart c).hL) (U := (OC.chart c).U) (hU := (OC.chart c).hU)
        (hUL := (OC.chart c).hUL) (levelCoverTrue U 𝔫).E.O' p 1
        (cuspStepRay p c) (Quotient.out (s := cuspDiaSetoid p 𝔫) ⟦c⟧)))
    (transportTriv_heq_rfl H.linω (OC.cuspStepG (cuspDiaAct p 𝔞 c))⁻¹ (ι_orb ⟦cuspDiaAct p 𝔞 c⟧)
      (ι_cl (cuspDiaAct p 𝔞 c)) (hstep_ι (cuspDiaAct p 𝔞 c))
      (triv_orb ⟦cuspDiaAct p 𝔞 c⟧) (puncturedSignUnit (L := (OC.chart (cuspDiaAct p 𝔞 c)).L)
        (M := (OC.chart (cuspDiaAct p 𝔞 c)).M_hi)
        (hL := (OC.chart (cuspDiaAct p 𝔞 c)).hL) (U := (OC.chart (cuspDiaAct p 𝔞 c)).U)
        (hU := (OC.chart (cuspDiaAct p 𝔞 c)).hU) (hUL := (OC.chart (cuspDiaAct p 𝔞 c)).hUL)
        (levelCoverTrue U 𝔫).E.O' p 1
        (cuspStepRay p (cuspDiaAct p 𝔞 c)) (Quotient.out (s := cuspDiaSetoid p 𝔫) ⟦cuspDiaAct p 𝔞 c⟧)))
    hconst
    (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspClosedPt_act_eq OC hsec_g)
      (levelCoverTrue U 𝔫).E.O' _ _ hconst (ι_cl c) (ι_cl (cuspDiaAct p 𝔞 c))
      (hι_cl c) (hι_cl (cuspDiaAct p 𝔞 c)))
    (hstab_orb ⟦c⟧ (cuspStepConjG OC c (cuspDiaAct p 𝔞 c) g) hfix_q)
  have hdia_s : (levelCoverTrue U 𝔫).eDia
        (QuotientGroup.mk ((OC.cuspStepG c)⁻¹ * g * OC.cuspStepG (cuspDiaAct p 𝔞 c))) =
      (cuspStepRay p (cuspDiaAct p 𝔞 c))⁻¹ * rayClassMk (narrowRayModulus 𝔫) 𝔞 * cuspStepRay p c := by
    rw [← hg_dia]; exact eDia_cuspStepConjG_eq OC hstep c (cuspDiaAct p 𝔞 c) g
  rw [hdia_s, ← cuspDiaBorelSign_eq_step_mul_stab 1 hpos 𝔞 c] at h1
  exact (congrArg (· ^ k) h1).trans (by rw [← map_pow, ← map_pow, cuspDiaBorelSign_pow_eq p k 𝔞 c])

/-- **Unconditional `hcocycle_stab_cl` from `hcocycle_dia_cl`** by setting `𝔞 = 1`. -/
theorem hcocycle_stab_cl_of_dia_cl
    {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) pkgHT.Q.toPow.toQuot}
    (C : S7TateCoreCtx hg U 𝔫 H_lin pkgHT OC H)
    (hpos : HPosProp F p 𝔫)
    (hdia : ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (g : (levelCoverTrue U 𝔫).G)
      (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
        rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hsec_g) (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g
        (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c))
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' _ hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspClosedPt_act_eq OC hsec_g)
          (levelCoverTrue U 𝔫).E.O' (C.e_cl c) (C.e_cl (cuspDiaAct p 𝔞 c)) hconst
          (C.ι_cl c) (C.ι_cl (cuspDiaAct p 𝔞 c)) (C.hι_cl c) (C.hι_cl (cuspDiaAct p 𝔞 c)))
        (C.triv_cl c) (C.triv_cl (cuspDiaAct p 𝔞 c))) =
        puncturedCuspGlobalRingHom _ _
          (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
            (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)))
    (r : Fin H.m) (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
    (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
      (OC.chart c).section_)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
      (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hfix) (C.e_cl c) (C.e_cl c) x) =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x) :
    evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (C.ι_cl c) (C.ι_cl c)
      (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' _ hconst)
      (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspClosedPt_act_eq OC hfix)
        (levelCoverTrue U 𝔫).E.O' (C.e_cl c) (C.e_cl c) hconst
        (C.ι_cl c) (C.ι_cl c) (C.hι_cl c) (C.hι_cl c))
      (C.triv_cl c) (C.triv_cl c)) = 1 := by
  have hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk h.1) =
      rayClassMk (narrowRayModulus 𝔫) 1 := by
    rw [(QuotientGroup.eq_one_iff h.1).mpr h.2, map_one, map_one]
  have h1 := hdia r 1 c h.1 hg_dia
  have hsign1 : cuspDiaBorelSign (O := (levelCoverTrue U 𝔫).E.O') p (2 * r.1 + 1 : ℤ) 1 c = 1 :=
    cuspDiaBorelSign_one (2 * r.1 + 1 : ℤ) hpos c
  have hgen : ∀ (c' : CuspPUnramFin p 𝔫) (hc' : c' = c),
      (∀ (hs : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c').section_)
        (hc : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hs) (C.e_cl c) (C.e_cl c') x) =
          FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
        evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (C.ι_cl c) (C.ι_cl c')
          (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' _ hc)
          (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspClosedPt_act_eq OC hs)
            (levelCoverTrue U 𝔫).E.O' (C.e_cl c) (C.e_cl c') hc
            (C.ι_cl c) (C.ι_cl c') (C.hι_cl c) (C.hι_cl c'))
          (C.triv_cl c) (C.triv_cl c')) = 1) →
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (C.ι_cl c) (C.ι_cl c)
        (formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' _ hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspClosedPt_act_eq OC hfix)
          (levelCoverTrue U 𝔫).E.O' (C.e_cl c) (C.e_cl c) hconst
          (C.ι_cl c) (C.ι_cl c) (C.hι_cl c) (C.hι_cl c))
        (C.triv_cl c) (C.triv_cl c)) = 1 := by
    intro c' hc' H'; subst hc'; exact H' hfix hconst
  exact hgen (cuspDiaAct p 1 c) (cuspDiaAct_one p c) fun hs hc ↦ by
    rw [h1 hs hc, hsign1, map_one, map_one]

end StepTransportAndReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
