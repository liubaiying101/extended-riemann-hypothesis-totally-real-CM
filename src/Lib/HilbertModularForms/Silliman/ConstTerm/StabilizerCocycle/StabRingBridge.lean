module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelStabSupp
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.StabOrbitReduce
import Mathlib.Tactic.HaveI

/-!
# Stabilizer-Ring Reduction from Orbit Charts

Bundles `OrbitBorelStabData` (split-Borel `q`-expansion action data on each orbit chart
`OC.chartOrb q`) and produces:
1. `S7TateStabSuppData`, `mkS7TateStabSuppData`, `hstab_ring_cl_supp`, `hstab_ring_gen_supp`:
   all-`p` (including `p = 2`) support and unit characterization of `Stab_{H₁}`-invariants.
2. `mkS7TateStabData`: adapter into `S7TateStabData`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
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
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section OrbitAndTrueCoverBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Predicate asserting that a cusp-fixing automorphism `a : Y ⟶ Y` acts on both closed-point and
generic-point completed-stalk `q`-series via `borelQSeriesHom u t`. -/
def orbitActMatchesBorel {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {b : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' b) (B : CompletedStalkHFracBundle D)
    (φO : O' →+* ℂ) (hφ : Function.Injective φO)
    (a : Y ⟶ Y) [IsIso a] (hfix : D.section_ ≫ a = D.section_)
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (t : F) : Prop :=
  (∀ f : D.T, mapFormalQSeries φO
      (formalCuspRingEquivOfAut a (orbClosedPt_act_eq D hfix) B.e_cl B.e_cl f).1.1 =
    borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
      (unit_mul_mem_fracIdeal u D.M_hi) (mapFormalQSeries φO f.1.1)) ∧
  (∀ f : D.TK, mapFormalQSeries (IsFractionRing.lift (K := FractionRing O') hφ)
      (formalCuspRingEquivOfAut a (orbGenericPt_act_eq D hfix) B.e_gen B.e_gen f).1.1 =
    borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
      (unit_mul_mem_fracIdeal u D.M_hi)
      (mapFormalQSeries (IsFractionRing.lift (K := FractionRing O') hφ) f.1.1))

/-- Abstract split affine-Borel `q`-expansion action data on a cusp chart `D` with automorphism
action `σ : G₀ →* Aut Y` restricted to elements satisfying `P_grp`. -/
structure BorelStabDataAux {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {b : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' b) (B : CompletedStalkHFracBundle D)
    (φO : O' →+* ℂ) (hφ : Function.Injective φO)
    {G₀ : Type} [Group G₀] (σ : G₀ →* Aut Y) (P_grp : G₀ → Prop) : Type where
  U_grp : Subgroup (𝓞 F)ˣ
  hU_le : D.U ≤ U_grp
  hU_grp : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL_big : ∀ u ∈ U_grp, ∀ ν ∈ D.L, ((u : (𝓞 F)ˣ) : F) * ν ∈ D.L
  N_lat : AddSubgroup F
  hUN : ∀ u ∈ U_grp, ∀ t ∈ N_lat, ((u : (𝓞 F)ˣ) : F) * t ∈ N_lat
  hact : ∀ (h : G₀) (_hproj : P_grp h) (hfix : D.section_ ≫ (σ h).asIso.hom = D.section_),
    ∃ (u : (𝓞 F)ˣ) (hu : u ∈ U_grp) (t : F), t ∈ N_lat ∧
      orbitActMatchesBorel D B φO hφ (σ h).asIso.hom hfix u (hU_grp hu) t
  htrans : ∀ t ∈ N_lat, ∃ (h : G₀) (_hproj : P_grp h)
    (hfix : D.section_ ≫ (σ h).asIso.hom = D.section_),
    orbitActMatchesBorel D B φO hφ (σ h).asIso.hom hfix 1 (hU_grp (one_mem U_grp)) t
  hunit : ∀ (u : (𝓞 F)ˣ) (hu : u ∈ U_grp), ∃ (t : F), t ∈ N_lat ∧
    ∃ (h : G₀) (_hproj : P_grp h) (hfix : D.section_ ≫ (σ h).asIso.hom = D.section_),
    orbitActMatchesBorel D B φO hφ (σ h).asIso.hom hfix u (hU_grp hu) t

private lemma borelStabDataAux_cl_supp {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}}
    {b : Y ⟶ Spec (.of O')} {D : FormalCuspChartData (F := F) O' b}
    {B : CompletedStalkHFracBundle D} {φO : O' →+* ℂ} {hφ : Function.Injective φO}
    {G₀ : Type} [Group G₀] {σ : G₀ →* Aut Y} {P_grp : G₀ → Prop}
    (sd : BorelStabDataAux D B φO hφ σ P_grp) (f : D.T) :
    (∀ (h : G₀) (_hp : P_grp h) (hf : D.section_ ≫ (σ h).asIso.hom = D.section_),
        formalCuspRingEquivOfAut (σ h).asIso.hom (orbClosedPt_act_eq D hf) B.e_cl B.e_cl f = f) ↔
      (∀ u : sd.U_grp, FormalQSeries.smulUnit u.1 (sd.hU_grp u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport D.M_hi, ν.1 ∉ traceDualSubmodule D.L sd.N_lat → f.1.1.coeff ν = 0) := by
  let S₀ := {h : G₀ // P_grp h ∧ D.section_ ≫ (σ h).asIso.hom = D.section_}
  let σ₀ : S₀ → (D.T ≃+* D.T) := fun s ↦
    formalCuspRingEquivOfAut (σ s.1).asIso.hom (orbClosedPt_act_eq D s.2.2) B.e_cl B.e_cl
  have h2 := borel_stab_ring_iff_supp (U_grp := sd.U_grp) (hU_grp := sd.hU_grp) (N := sd.N_lat)
    φO hφ σ₀
    (fun s ↦ by obtain ⟨u, hu, t, ht, hm⟩ := sd.hact s.1 s.2.1 s.2.2; exact ⟨u, hu, t, ht, hm.1⟩)
    (fun t ht ↦ by obtain ⟨h, hp, hf, hm⟩ := sd.htrans t ht; exact ⟨⟨h, hp, hf⟩, hm.1⟩)
    (fun u hu ↦ by
      obtain ⟨t, ht, h, hp, hf, hm⟩ := sd.hunit u hu; exact ⟨t, ht, ⟨h, hp, hf⟩, hm.1⟩) f
  exact ⟨fun H ↦ h2.mp fun s ↦ H s.1 s.2.1 s.2.2, fun H h hp hf ↦ h2.mpr H ⟨h, hp, hf⟩⟩

private lemma borelStabDataAux_gen_supp {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}}
    {b : Y ⟶ Spec (.of O')} {D : FormalCuspChartData (F := F) O' b}
    {B : CompletedStalkHFracBundle D} {φO : O' →+* ℂ} {hφ : Function.Injective φO}
    {G₀ : Type} [Group G₀] {σ : G₀ →* Aut Y} {P_grp : G₀ → Prop}
    (sd : BorelStabDataAux D B φO hφ σ P_grp) (f : D.TK) :
    (∀ (h : G₀) (_hp : P_grp h) (hf : D.section_ ≫ (σ h).asIso.hom = D.section_),
        formalCuspRingEquivOfAut (σ h).asIso.hom
          (orbGenericPt_act_eq D hf) B.e_gen B.e_gen f = f) ↔
      (∀ u : sd.U_grp, FormalQSeries.smulUnit u.1 (sd.hU_grp u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport D.M_hi, ν.1 ∉ traceDualSubmodule D.L sd.N_lat → f.1.1.coeff ν = 0) := by
  let φK : FractionRing O' →+* ℂ := IsFractionRing.lift (K := FractionRing O') hφ
  let S₀ := {h : G₀ // P_grp h ∧ D.section_ ≫ (σ h).asIso.hom = D.section_}
  let σ₀ : S₀ → (D.TK ≃+* D.TK) := fun s ↦
    formalCuspRingEquivOfAut (σ s.1).asIso.hom (orbGenericPt_act_eq D s.2.2) B.e_gen B.e_gen
  have h2 := borel_stab_ring_iff_supp (U_grp := sd.U_grp) (hU_grp := sd.hU_grp) (N := sd.N_lat)
    φK φK.injective σ₀
    (fun s ↦ by obtain ⟨u, hu, t, ht, hm⟩ := sd.hact s.1 s.2.1 s.2.2; exact ⟨u, hu, t, ht, hm.2⟩)
    (fun t ht ↦ by obtain ⟨h, hp, hf, hm⟩ := sd.htrans t ht; exact ⟨⟨h, hp, hf⟩, hm.2⟩)
    (fun u hu ↦ by
      obtain ⟨t, ht, h, hp, hf, hm⟩ := sd.hunit u hu; exact ⟨t, ht, ⟨h, hp, hf⟩, hm.2⟩) f
  exact ⟨fun H ↦ h2.mp fun s ↦ H s.1 s.2.1 s.2.2, fun H h hp hf ↦ h2.mpr H ⟨h, hp, hf⟩⟩

/-- Split affine-Borel `q`-expansion action data on an orbit cusp chart `D_orb` of `yOrbUnr U 𝔫 o`
(supplied by `OrbitChartInst` after splitting the Borel stabilizer). -/
abbrev OrbitBorelStabData (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫)
    (D_orb :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (B_orb :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CompletedStalkHFracBundle D_orb)
    (φO : U.S.OUnr →+* ℂ) : Type :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  BorelStabDataAux D_orb B_orb φO (oUnr_hom_injective U φO) (yOrbUnrAct U 𝔫 o)
    (fun h ↦ orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o) h = 1)

/-- All-`p` lattice + unit stabilizer data per cusp (without `N_trans`/`χ_trans`/`hχ_sep`). -/
structure S7TateStabSuppData {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) : Type where
  Lat : CuspPUnramFin p 𝔫 → Submodule ℤ F
  hLat_le : ∀ c : CuspPUnramFin p 𝔫, Lat c ≤ (OC.chart c).L
  U_grp : CuspPUnramFin p 𝔫 → Subgroup (𝓞 F)ˣ
  hU_le : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U ≤ U_grp c
  hU_grp : ∀ c : CuspPUnramFin p 𝔫, U_grp c ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL_small : ∀ (c : CuspPUnramFin p 𝔫),
    ∀ u ∈ U_grp c, ∀ ν ∈ Lat c, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat c
  hUL_big : ∀ (c : CuspPUnramFin p 𝔫),
    ∀ u ∈ U_grp c, ∀ ν ∈ (OC.chart c).L, ((u : (𝓞 F)ˣ) : F) * ν ∈ (OC.chart c).L

/-- Builds `S7TateStabSuppData OC` unconditionally from per-orbit `OrbitBorelStabData`. -/
def mkS7TateStabSuppData {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : U.S.OUnr →+* ℂ)
    (SD : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      OrbitBorelStabData U 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO) :
    S7TateStabSuppData OC where
  Lat c := traceDualSubmodule (OC.chartOrb ⟦c⟧).L (SD ⟦c⟧).N_lat
  hLat_le _ := traceDualSubmodule_le _ _
  U_grp c := (SD ⟦c⟧).U_grp
  hU_le c := (SD ⟦c⟧).hU_le
  hU_grp c := (SD ⟦c⟧).hU_grp
  hUL_small c _ hu _ hν := traceDualSubmodule_smul_mem (SD ⟦c⟧).hUL_big (SD ⟦c⟧).hUN hu hν
  hUL_big c := (SD ⟦c⟧).hUL_big

/-- **All-`p` closed-point `hstab_ring_cl` (support + unit form).** -/
theorem hstab_ring_cl_supp {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : U.S.OUnr →+* ℂ)
    (SD : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      OrbitBorelStabData U 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO)
    (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O') :
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c
    let S := mkS7TateStabSuppData OC B_orb φO SD
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) B_true.e_cl B_true.e_cl f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  exact (stab_inv_cl_iff_orbit OC B_orb c f).trans (borelStabDataAux_cl_supp (SD ⟦c⟧) f)

/-- **All-`p` generic-point `hstab_ring_gen` (support + unit form).** -/
theorem hstab_ring_gen_supp {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : U.S.OUnr →+* ℂ)
    (SD : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      OrbitBorelStabData U 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO)
    (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')) :
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb c
    let S := mkS7TateStabSuppData OC B_orb φO SD
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (orbGenericPt_act_eq (OC.chart c) hfix) B_true.e_gen B_true.e_gen f = f) ↔
      (∀ u : S.U_grp c, FormalQSeries.smulUnit u.1 (S.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ S.Lat c → f.1.1.coeff ν = 0) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  exact (stab_inv_gen_iff_orbit OC B_orb c f).trans (borelStabDataAux_gen_supp (SD ⟦c⟧) f)

/-- Direct adapter into post-U2 `FinalGlue/Input.lean` `S7TateStabData` (all-`p`, no `χ_trans`). -/
def mkS7TateStabData {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (φO : U.S.OUnr →+* ℂ)
    (SD : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      OrbitBorelStabData U 𝔫 (OC.orbIdx q) (OC.chartOrb q) (B_orb q) φO) :
    S7TateStabData OC :=
  let S := mkS7TateStabSuppData OC B_orb φO SD
  { Lat := S.Lat
    hLat_le := S.hLat_le
    U_grp := S.U_grp
    hU_le := S.hU_le
    hU_grp := S.hU_grp
    hUL_small := S.hUL_small
    hUL_big := S.hUL_big }

end OrbitAndTrueCoverBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
