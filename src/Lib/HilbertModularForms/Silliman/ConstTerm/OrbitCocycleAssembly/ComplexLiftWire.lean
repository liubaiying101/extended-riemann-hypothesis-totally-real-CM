module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.OrbitBorelStabWire
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabCocycleEvalGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.TightenedOrbitSiegel
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelStabSupp
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleGlobEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitStepTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitGroup
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.BorelActCompleted
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.OrbitBorelStabHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabCuspSep
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.AutRingNaturality
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelAutomorphy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI

/-!
# Unconditional Complex Lift and Orbit-Stabilizer Factorization

Constructs for every orbit `q : Quotient (cuspDiaSetoid p 𝔫)` on `orbitIn_unconditional` and
`siegelIn_unconditional`:
1. `η_unr_unconditional`, `hη_p_unconditional`, `hη_over_unconditional`: lift of `cuspGlobPt` to
   `(levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme` over `Spec.map (ofHom φO)`.
2. `borelSign_eq_cuspDiaRaySign_of_choice`: Borel sign identity for any `GeneralCuspLiftChoice`
   (including `compQ ≠ 1`, without assuming `mkAdelicCusp 𝔫 (diagEmb g_q⁻¹ * componentRep P c₀) = c₀.1`).
3. `hstab_lift_unconditional`: normalized `βs * γ_s` decomposition of `orbDiaSub` for every
   stabilizer `g_s` of the embedded orbit cusp section, together with completed-stalk Borel action.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing
  Limits MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section ComplexLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `cuspGlobPt` lies over `Spec.map (ofHom U.G.ιO)`. -/
theorem cuspGlobPt_over (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    cuspGlobPt P p 𝔫 o q₀ γ_q τ ≫ (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).ι ≫
        yTrueBaseμ (mkTrueSetup P p 𝔫).G 𝔫 =
      Spec.map (CommRingCat.ofHom (mkTrueSetup P p 𝔫).G.ιO) := by
  let U := mkTrueSetup P p 𝔫
  have hinv : (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q₀⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q₀⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
      (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q₀ := by
    rw [← yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q₀⟩, Iso.inv_hom_id_assoc]
  have hbase : yTrueιμ U.G 𝔫 o q₀ ≫ yTrueBaseμ U.G 𝔫 = yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o) :=
    yTrueιOfField_base U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q₀
  dsimp only [cuspGlobPt, sheetIncl]
  rw [Category.assoc, Category.assoc, ← Category.assoc (yTrueSubOpenμ U.G 𝔫 ⟨o, q₀⟩).ι,
    ← Category.assoc (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q₀⟩).inv, hinv, Category.assoc, hbase,
    ← Category.assoc, yOrbAbelianComplexPt_comp_ι]
  exact yOrbComplexPt_base U.G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • τ)

/-- Unconditional lift of `cuspGlobPt` to `(levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme`
over `Spec.map (CommRingCat.ofHom φO)`. -/
def η_unr_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    Spec (.of ℂ) ⟶ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme :=
  let U := mkTrueSetup P p 𝔫
  let η₀ : Spec (.of ℂ) ⟶ (levelCoverTrue U 𝔫).Y' :=
    pullback.lift
      (cuspGlobPt P p 𝔫 o q₀ γ_q τ ≫ (yTrueAbelianOpenμ U.G 𝔫).ι)
      (Spec.map (CommRingCat.ofHom φO))
      ((Category.assoc (cuspGlobPt P p 𝔫 o q₀ γ_q τ) (yTrueAbelianOpenμ U.G 𝔫).ι
          (yTrueBaseμ U.G 𝔫)).trans
        ((cuspGlobPt_over P p 𝔫 o q₀ γ_q τ).trans
          (by
            change Spec.map (CommRingCat.ofHom U.G.ιO) =
              Spec.map (CommRingCat.ofHom φO) ≫ Spec.map (CommRingCat.ofHom U.S.toUnr)
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφO])))
  IsOpenImmersion.lift (levelCoverTrueAbelianOpen U 𝔫).ι η₀ (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change levelCoverTrueToGlobal U 𝔫 (η₀ x) ∈ yTrueAbelianOpenμ U.G 𝔫
    rw [← Scheme.Hom.comp_apply]
    have hfst : η₀ ≫ levelCoverTrueToGlobal U 𝔫 =
        cuspGlobPt P p 𝔫 o q₀ γ_q τ ≫ (yTrueAbelianOpenμ U.G 𝔫).ι := pullback.lift_fst _ _ _
    rw [hfst, Scheme.Hom.comp_apply]
    exact (cuspGlobPt P p 𝔫 o q₀ γ_q τ x).2)

theorem hη_p_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
          (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) =
      cuspGlobPt P p 𝔫 o q₀ γ_q τ := by
  let U := mkTrueSetup P p 𝔫
  apply (cancel_mono (yTrueAbelianOpenμ U.G 𝔫).ι).mp
  exact (Category.assoc (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
      (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
      (yTrueAbelianOpenμ U.G 𝔫).ι).trans
    ((congrArg (_ ≫ ·) (Scheme.Hom.resLE_comp_ι _ _)).trans
      ((Category.assoc (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
          (levelCoverTrueAbelianOpen U 𝔫).ι (levelCoverTrueToGlobal U 𝔫)).symm.trans
        ((congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _)).trans
          (pullback.lift_fst _ _ _))))

theorem hη_over_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY' =
      Spec.map (CommRingCat.ofHom φO) := by
  exact (Category.assoc (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ)
      (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι
      (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY').symm.trans
    ((congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ _)).trans
      (pullback.lift_snd _ _ _))

/-- Borel sign of `ch.normalize.g_q⁻¹ * γ * ch.normalize.g_q` matches `cuspDiaRaySign` at
`Quotient.out q` for every `GeneralCuspLiftChoice` (including sheets with `compQ ≠ 1`). -/
theorem borelSign_eq_cuspDiaRaySign_of_choice {O : Type} [CommRing O]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q)
    (k : ℤ) (hpos : HPosProp F p 𝔫)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)))
    (hb : ch.normalize.g_q⁻¹ * (γ : GL (Fin 2) F) * ch.normalize.g_q ∈ BorelPlus F) :
    borelSign k O (ch.normalize.g_q⁻¹ * (γ : GL (Fin 2) F) * ch.normalize.g_q) =
      cuspDiaRaySign (O := O) p k
        (diamondOrbitProj P 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) γ).1 (Quotient.out q) := by
  let ch' := ch.normalize
  let c₀ := orbitBaseClass 𝔫 (orbIdx ch.pkg q)
  let b := ch'.g_q⁻¹ * (γ : GL (Fin 2) F) * ch'.g_q
  let 𝔞 := diamondOrbitIdeal P 𝔫 c₀ γ
  obtain ⟨u, hu, heq⟩ := diamondOrbit_cusp_double_coset ch'.g_q γ
  obtain ⟨u_j, s_j, hu_j, hdec⟩ := orbitElem_adelic_decomp U.G 𝔫 c₀ 1 (compQ ch'.pkg q)
  have hgq_rel : diagEmb ch'.g_q⁻¹ * componentRep P c₀ =
      cuspRepToGL P ch'.𝒜_P * u_j * (scalarGL s_j)⁻¹ := by
    have hinv : ch'.g_q⁻¹ = ch'.𝒜_P.mat⁻¹ * orbitElem U.G 𝔫 c₀ 1 (compQ ch'.pkg q) := by
      rw [ch'.hg_q, mul_inv_rev, inv_inv]; rfl
    rw [hinv, map_mul, mul_assoc, hdec]
    change diagEmb ch'.𝒜_P.mat⁻¹ *
      (componentRep P (orbitClass 𝔫 ch'.c₀ (compQ ch'.pkg q)) * u_j * (scalarGL s_j)⁻¹) = _
    rw [← ch'.hc_q, ← ch'.h𝒜_cl]
    simp only [cuspRepToGL, mul_assoc]
  have h𝒜 : cuspRepToGL P ch'.𝒜_P =
      diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL s_j * u_j⁻¹ := by
    rw [hgq_rel]; simp only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one]
  let u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := u_j * u * u_j⁻¹
  have hu' : u' ∈ K1 𝔫 := (K1 𝔫).mul_mem ((K1 𝔫).mul_mem hu_j hu) ((K1 𝔫).inv_mem hu_j)
  have hsc_comm (s : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      scalarGL s * g = g * scalarGL s :=
    Units.ext (by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  have heq' : cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb b⁻¹ * cuspRepToGL P ch'.𝒜_P * u' := by
    calc cuspRepToGL P ch'.𝒜_P * scalarGL (primeToIdele 𝔫 𝔞)
        = (diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL s_j * u_j⁻¹) *
            scalarGL (primeToIdele 𝔫 𝔞) := by rw [h𝒜]
      _ = (diagEmb ch'.g_q⁻¹ * componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞)) *
            scalarGL s_j * u_j⁻¹ := by
          simp only [mul_assoc]
          rw [← hsc_comm (primeToIdele 𝔫 𝔞) u_j⁻¹, ← mul_assoc (scalarGL s_j),
            ← hsc_comm (primeToIdele 𝔫 𝔞) (scalarGL s_j), mul_assoc]
      _ = (diagEmb b⁻¹ * (diagEmb ch'.g_q⁻¹ * componentRep P c₀) * u) *
            scalarGL s_j * u_j⁻¹ := by rw [heq]
      _ = diagEmb b⁻¹ * (cuspRepToGL P ch'.𝒜_P * u_j * (scalarGL s_j)⁻¹) * u *
            scalarGL s_j * u_j⁻¹ := by rw [hgq_rel]
      _ = diagEmb b⁻¹ * cuspRepToGL P ch'.𝒜_P *
            (u_j * ((scalarGL s_j)⁻¹ * (u * scalarGL s_j)) * u_j⁻¹) := by simp only [mul_assoc]
      _ = diagEmb b⁻¹ * cuspRepToGL P ch'.𝒜_P * u' := by
          rw [← hsc_comm s_j u, inv_mul_cancel_left]
  have hstab := (cuspDiaBorelSign_stab_eq (O := O) k hpos 𝔞 (Quotient.out q)
    ch'.h𝒜_cusp (inv_mem hb) hu' heq').2
  rw [borelSign_inv_eq _ hb] at hstab
  change borelSign k O b = cuspDiaRaySign (O := O) p k (rayClassMk (narrowRayModulus 𝔫) 𝔞) _
  rw [cuspDiaRaySign_rayClassMk k hpos, hstab]

private lemma mapFormalQSeries_aut_orbitEmbedded
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (q : Quotient (cuspDiaSetoid p 𝔫)) (g_s : (levelCoverTrue U 𝔫).G)
    (hq : ((g_s : TrueCoverGroup U.G 𝔫)⁻¹.1 (OC.orbIdx q)).1.2 • OC.compQ q = OC.compQ q)
    (hfix_q : (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).section_ ≫
        ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom =
      (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).section_)
    (hfix_orb : (OC.chartOrb q).section_ ≫
        (yOrbUnrAct U 𝔫 (OC.orbIdx q)
          (yTrueActElem U.G 𝔫 (g_s : TrueCoverGroup U.G 𝔫)⁻¹ (OC.orbIdx q) (OC.compQ q))).asIso.hom =
      (OC.chartOrb q).section_)
    (φO : U.S.OUnr →+* ℂ)
    (f : (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    mapFormalQSeries φO
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom
          (orbClosedPt_act_eq _ hfix_q)
          (orbitEmbeddedBundle OC B_orb q).e_cl
          (orbitEmbeddedBundle OC B_orb q).e_cl f).1.1 =
      mapFormalQSeries φO
        (formalCuspRingEquivOfAut
          (yOrbUnrAct U 𝔫 (OC.orbIdx q)
            (yTrueActElem U.G 𝔫 (g_s : TrueCoverGroup U.G 𝔫)⁻¹ (OC.orbIdx q) (OC.compQ q))).asIso.hom
          (orbClosedPt_act_eq (OC.chartOrb q) hfix_orb)
          (B_orb q).e_cl (B_orb q).e_cl f).1.1 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q)
  have hOI := formalCuspRingEquivOfAut_openImmersion
    (yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q)) (yTrueUnrι U 𝔫 (OC.orbIdx q) (OC.compQ q))
    (yOrbUnrAct U 𝔫 (OC.orbIdx q)
      (yTrueActElem U.G 𝔫 (g_s : TrueCoverGroup U.G 𝔫)⁻¹ (OC.orbIdx q) (OC.compQ q))).asIso.hom
    ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom
    (yOrbUnrAct_comp_yTrueUnrι_of_fix U 𝔫 (OC.orbIdx q) (OC.compQ q)
      (g_s : TrueCoverGroup U.G 𝔫)⁻¹ hq)
    (chartOfOpenImmersion_c (OC.chartOrb q) _ (yTrueUnrι_base U 𝔫 (OC.orbIdx q) (OC.compQ q)))
    (chartOfOpenImmersion_c (OC.chartOrb q) _ (yTrueUnrι_base U 𝔫 (OC.orbIdx q) (OC.compQ q)))
    (orbClosedPt_act_eq (OC.chartOrb q) hfix_orb) (orbClosedPt_act_eq _ hfix_q)
    (B_orb q).e_cl (B_orb q).e_cl
  exact congrArg (fun x : (OC.chartOrb q).T ↦ mapFormalQSeries φO x.1.1) (DFunLike.congr_fun hOI f)

/-- Unconditional normalized stabilizer factorization and completed-stalk Borel action on each
embedded orbit cusp chart of `orbitIn_unconditional` + `siegelIn_unconditional`. -/
theorem hstab_lift_unconditional (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (hg : 2 ≤ Module.finrank ℚ F) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (pkgHT : TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫))
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (g_s : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).G)
    (hfix_q : (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫
          (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (compQ (mkPrimeToPCuspPackage p 𝔫) q)
          ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)).section_ ≫
        ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).σY' g_s⁻¹).asIso.hom =
      (chartOfYOrbUnr (mkTrueSetup P p 𝔫) 𝔫
        (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (compQ (mkPrimeToPCuspPackage p 𝔫) q)
        ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)).section_) :
    let U := mkTrueSetup P p 𝔫
    let OC := mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q
      (orbitIn_unconditional P p 𝔫 hg hsqf)
    let o := orbIdx (mkPrimeToPCuspPackage p 𝔫) q
    let q₀ := compQ (mkPrimeToPCuspPackage p 𝔫) q
    let c₀ := orbitBaseClass 𝔫 o
    let γ_q := (compat_unconditional P p 𝔫 hg hsqf q).g_q
    let D_q := chartOfYOrbUnr U 𝔫 o q₀ ((orbitIn_unconditional P p 𝔫 hg hsqf).chartOrb q)
    let B_q := orbitEmbeddedBundle OC (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q
    trueCoverActQ P p 𝔫 o (g_s : TrueCoverGroup U.G 𝔫)⁻¹ q₀ = q₀ ∧
    ∃ (βs γ_s : diamondOrbitSubgroup P 𝔫 c₀),
      orbDiaSub U c₀ (yTrueActElem U.G 𝔫 (g_s : TrueCoverGroup U.G 𝔫)⁻¹ o q₀)⁻¹ = βs * γ_s ∧
      ((βs : GL (Fin 2) F).det : F) = 1 ∧
      (βs : GL (Fin 2) F) ∈ GammaPrincipal P (rmLevelIdeal (P.t c₀) (U.G.he c₀).1
        (ne_zero_of_isTotallyPositive (U.G.he c₀).2.1)
        (mul_ne_zero (pow_ne_zero (U.G.i c₀) (U.G.hr c₀).pos.ne')
          (mul_ne_zero (mul_ne_zero (U.G.hr c₀).pos.ne' (U.G.hr c₀).pos.ne') one_ne_zero))) c₀ ∧
      yOrbActμ U.G 𝔫 c₀ (QuotientGroup.mk βs) = 1 ∧
      (diamondOrbitProj P 𝔫 c₀ γ_s).1 = (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_s) ∧
      γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q ∈ BorelPlus F ∧
      ∀ (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)),
        ((u : 𝓞 F) : F) =
          ((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 /
          ((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 →
        ∀ (f : D_q.T),
          mapFormalQSeries φO
            (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom
              (orbClosedPt_act_eq D_q hfix_q) B_q.e_cl B_q.e_cl f).1.1 =
          borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu)
            (((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 /
              ((γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1)
            (unit_mul_mem_fracIdeal u D_q.M_hi)
            (mapFormalQSeries φO f.1.1) := by
  let U := mkTrueSetup P p 𝔫
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let o := orbIdx (mkPrimeToPCuspPackage p 𝔫) q
  let q₀ := compQ (mkPrimeToPCuspPackage p 𝔫) q
  let c₀ := orbitBaseClass 𝔫 o
  let I' := orbitIn_unconditional P p 𝔫 hg hsqf
  let D' := I'.chartOrb q
  let B := (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q
  let C' := compat_unconditional P p 𝔫 hg hsqf q
  let pkg := siegelPkg_unconditional P p 𝔫 hg q
  let sp := tightenSpec_unconditional P p 𝔫 hg hsqf q
  let E := exactCuspStab_unconditional P p 𝔫 hg hsqf q
  let D_q := chartOfYOrbUnr U 𝔫 o q₀ D'
  let _ : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  obtain ⟨hq, ⟨_, hproj⟩, hfix_orb⟩ := orbitStab_of_trueCoverStab U 𝔫 o q₀ D' g_s hfix_q
  have haug_D' : CuspChartAugLocus D' :=
    fun Q hQ hQc ↦ I'.haug_locus q D'.section_ D'.section_closedPoint (I'.hsec_cusp q) Q hQ
      (hQc.trans (ker_sectionCompletedEvalHom_self D').symm)
  let h_elem := yTrueActElem U.G 𝔫 (g_s : TrueCoverGroup U.G 𝔫)⁻¹ o q₀
  let γ := orbDiaSub U c₀ h_elem⁻¹
  have hmk_γ : QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) γ = h_elem :=
    (orbDiaSub_mk U c₀ h_elem⁻¹).trans (inv_inv h_elem)
  have hfix_γ : D'.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom = D'.section_ := by
    rwa [hmk_γ]
  obtain ⟨β', hβ'_gam, γ_s, hdet, hgp, -, hβ_actμ, hβ_actUnr, hfac, hb⟩ :=
    exists_norm_stab_mul_borel_of_section_fix hg (siegelPhi_extendsιO P p 𝔫) pkg sp
      (I'.hU_fin_orb q) haug_D' E (I'.hL_ne_orb q) γ hfix_γ
  let βs : diamondOrbitSubgroup P 𝔫 c₀ := ⟨β', Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hβ'_gam⟩
  have hproj_s : (diamondOrbitProj P 𝔫 c₀ γ_s).1 =
      (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_s) := by
    have hβ_proj : diamondOrbitProj P 𝔫 c₀ βs = 1 :=
      orbitG0Proj_mk_of_mem_Gamma U.G 𝔫 c₀ hβ'_gam
    have hγ_proj : diamondOrbitProj P 𝔫 c₀ γ =
        orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o) h_elem :=
      (congrArg (orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o)) hmk_γ)
    have hs_eq : diamondOrbitProj P 𝔫 c₀ γ_s = diamondOrbitProj P 𝔫 c₀ γ := by
      rw [hfac, map_mul, hβ_proj, one_mul]
    exact congrArg Subtype.val (hs_eq.trans (hγ_proj.trans hproj))
  have hact_eq : yOrbUnrAct U 𝔫 o h_elem = yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ_s) := by
    rw [← hmk_γ, hfac, QuotientGroup.mk_mul, map_mul, hβ_actUnr, one_mul]
  have hfix_γs : D'.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ_s)).asIso.hom = D'.section_ :=
    hact_eq ▸ hfix_orb
  refine ⟨hq, βs, γ_s, hfac, hdet, hgp, hβ_actμ, hproj_s, hb, fun u hu hu_eq f ↦ ?_⟩
  let b := C'.g_q⁻¹ * (γ_s : GL (Fin 2) F) * C'.g_q
  have hγg : (γ_s : GL (Fin 2) F) * C'.g_q = C'.g_q * b := by dsimp only [b]; group
  have hm := orbitActMatchesBorel_of_compat U 𝔫 o D' C' B φO hφO hb hγg hfix_γs u hu hu_eq
  have hm' := orbitActMatchesBorel_congr D' B φO (oUnr_hom_injective U φO)
    (congrArg (fun a : Aut (yOrbUnr U 𝔫 o) ↦ a.asIso.hom) hact_eq)
    (hfix₁ := hfix_orb) (hfix₂ := hfix_γs) hm
  exact (mapFormalQSeries_aut_orbitEmbedded
    (mkTrueOrbitCuspChartInput_of_orbitChartInst pkgHT.Q I')
    (siegelIn_unconditional P p 𝔫 hg hsqf).hfrac_orb q g_s hq hfix_q hfix_orb φO f).trans (hm'.1 f)

end ComplexLift

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
