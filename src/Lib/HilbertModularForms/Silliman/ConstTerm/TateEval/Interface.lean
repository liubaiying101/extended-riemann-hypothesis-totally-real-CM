module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspPointStalk
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport

/-!
# Formal Tate–Hodge Trivialization Interface on `levelCoverTrue`

Defines:
1. Orbit affine open neighborhoods `cuspOrbitV U 𝔫 Q OC q` on `Y_base = quotient (levelCoverTrue U 𝔫).σY'`
   with `Set.range (OC.toMultiCuspTateModel.sec c).base ⊆ cuspOrbitV ... ⟦c⟧`.
2. Input bundle `TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H` packaging formal Tate–Hodge
   trivializations at both closed char-`p` and generic char-`0` cusp points.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section OrbitAffineOpens

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma exists_cuspOrbitV (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ∃ V : (quotient (levelCoverTrue U 𝔫).σY').Opens,
      IsAffineOpen V ∧
      OC.toMultiCuspTateModel.sec (Quotient.out q) (closedPoint (levelCoverTrue U 𝔫).E.O') ∈ V := by
  let L := levelCoverTrue U 𝔫
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.toPow.toQuot.sBase⟩
  have hproj : (quotient L.σY').IsProjectiveOver L.E.O' :=
    isProjectiveOver_quotient L Q.toPow.toQuot
  let y_q := OC.toMultiCuspTateModel.sec (Quotient.out q) (closedPoint L.E.O')
  obtain ⟨V, hV, hyV, -⟩ := (quotient L.σY').exists_isAffineOpen_superset_of_isProjectiveOver
    L.E.O' (W := ⊤) (Set.finite_singleton y_q) (Set.subset_univ _)
  exact ⟨V, hV, hyV rfl⟩

/-- Affine open neighborhood on `quotient (levelCoverTrue U 𝔫).σY'` around the `G_dia`-orbit cusp
section `OC.toMultiCuspTateModel.sec (Quotient.out q)`. -/
def cuspOrbitV (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    (quotient (levelCoverTrue U 𝔫).σY').Opens :=
  (exists_cuspOrbitV U 𝔫 Q OC q).choose

theorem isAffineOpen_cuspOrbitV (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (q : Quotient (cuspDiaSetoid p 𝔫)) :
    IsAffineOpen (cuspOrbitV U 𝔫 Q OC q) :=
  (exists_cuspOrbitV U 𝔫 Q OC q).choose_spec.1

theorem range_sec_subset_cuspOrbitV (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) :
    Set.range (OC.toMultiCuspTateModel.sec c).base ⊆
      (cuspOrbitV U 𝔫 Q OC ⟦c⟧ : Set (quotient (levelCoverTrue U 𝔫).σY')) := by
  have hrel : (cuspDiaSetoid p 𝔫).r c (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))) :=
    Quotient.exact (Quotient.out_eq (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))).symm
  have hsec : OC.toMultiCuspTateModel.sec c =
      OC.toMultiCuspTateModel.sec (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))) :=
    cuspDiaSetoid_sec_eq OC.toMultiCuspTateModel hrel
  refine range_section_subset_open_of_closedPoint_mem (cuspOrbitV U 𝔫 Q OC ⟦c⟧)
    (OC.toMultiCuspTateModel.sec c) ?_
  rw [hsec]
  exact (exists_cuspOrbitV U 𝔫 Q OC ⟦c⟧).choose_spec.2

end OrbitAffineOpens

section Interface

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Target formal `q`-expansion ring over base `A` attached to cusp chart `OC.chart c`. -/
abbrev CuspFormalRing {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) (A : Type) [CommRing A] : Type :=
  FormalRingQ0Lat (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
    (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL A

/-- Pointwise evaluation of `(L.σY' g⁻¹).asIso.hom` at `closedPoint O'` from section compatibility. -/
theorem cuspClosedPt_act_eq {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) {c₁ c₂ : CuspPUnramFin p 𝔫}
    {g : (levelCoverTrue U 𝔫).G}
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_) :
    ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom (OC.chart c₁).c = (OC.chart c₂).c := by
  have h1 := congrArg (fun f : Spec (.of (levelCoverTrue U 𝔫).E.O') ⟶ _ ↦
    f (closedPoint (levelCoverTrue U 𝔫).E.O')) hsec
  change ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
      ((OC.chart c₁).section_ (closedPoint (levelCoverTrue U 𝔫).E.O')) =
    (OC.chart c₂).section_ (closedPoint (levelCoverTrue U 𝔫).E.O') at h1
  rwa [(OC.chart c₁).section_closedPoint, (OC.chart c₂).section_closedPoint] at h1

/-- Pointwise evaluation of `(L.σY' g⁻¹).asIso.hom` at `genericPoint O'` from section compatibility. -/
theorem cuspGenericPt_act_eq {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) {c₁ c₂ : CuspPUnramFin p 𝔫}
    {g : (levelCoverTrue U 𝔫).G}
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_) :
    ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        ((OC.chart c₁).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))) =
      (OC.chart c₂).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) :=
  congrArg (fun f : Spec (.of (levelCoverTrue U 𝔫).E.O') ⟶ _ ↦
    f (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))) hsec

/-- Pulls back a section of `H.ω^{⊗ k}` over `H.U'.ι ⁻¹ᵁ W` along `ι_z` and `triv_z`, and applies
Hartogs' theorem on `formalPuncturedCusp` to land in `FormalRingQ0Lat`. -/
def pullCuspFormalSeries {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L_cov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L_cov}
    (H : S7HodgeSheafOData L_cov Q) (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ}
    {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL U_sub hU hUL A))
    {z : L_cov.Y'} {W : L_cov.Y'.Opens} (hzW : z ∈ W)
    (e : AdicCompletion (maximalIdeal (L_cov.Y'.presheaf.stalk z))
        (L_cov.Y'.presheaf.stalk z) ≃+* FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι_z : ι_z ≫ H.U'.ι =
      (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU hUL A)
          (FormalRingQ0Lat.augIdeal A)).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L_cov.Y'.presheaf.stalk z) _))) ≫
        L_cov.Y'.fromSpecStalk z)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    FormalRingQ0Lat L M_hi hL U_sub hU hUL A :=
  let T := FormalRingQ0Lat L M_hi hL U_sub hU hUL A
  let _ := hU_fin
  have _ := hIC
  let e_hart : Γ((formalPuncturedCusp T (FormalRingQ0Lat.augIdeal A)).toScheme, ⊤) ≃+* T :=
    (puncturedCuspToSpecSections T (FormalRingQ0Lat.augIdeal A)).trans
      (formalPuncturedCusp_sectionsEquiv hg hL_ne A)
  e_hart (pullCuspSection H hzW e ι_z hι_z triv_z k s)

/-- Minimal abstract formal Tate-Hodge trivialization input on `levelCoverTrue U 𝔫` needed to
unconditionally construct `S7TateConstTermEvalData` (`WP6(E)` part 1) and
`TrueCuspStalkIdentOfTateEval` (`WP5(E)` + `WP6(E)` part 2) at both closed char-`p` and generic
char-`0` boundary points. -/
structure TrueCoverFormalHodgeTrivInput
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot) : Type 2 where
  hg : 2 ≤ Module.finrank ℚ F
  hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥
  hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex
  hz_cl : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).c ∉ H.U'
  hz_gen : ∀ c : CuspPUnramFin p 𝔫,
    (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∉ H.U'
  /-- Completed stalk isomorphism `Ô_{Y', z_cl c} ≃+* (OC.chart c).T` (`WP2(E)` `hfrac`). -/
  e_cl : ∀ c : CuspPUnramFin p 𝔫,
    AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c))
        ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) ≃+*
      CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O'
  he_cl_lift : ∀ c : CuspPUnramFin p 𝔫,
    (e_cl c).toRingHom = formalRingQ0LatAdicLiftHom (OC.chart c).ψ
  /-- Generic-point completed stalk isomorphism `Ô_{Y', z_gen c} ≃+* T_gen c`. -/
  e_gen : ∀ c : CuspPUnramFin p 𝔫,
    let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk z))
        ((levelCoverTrue U 𝔫).Y'.presheaf.stalk z) ≃+*
      CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')
  he_gen_O : ∀ (c : CuspPUnramFin p 𝔫) (o : (levelCoverTrue U 𝔫).E.O'),
    let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    (e_gen c (globalToCompletedStalk (levelCoverTrue U 𝔫).Y' z
        ((levelCoverTrue U 𝔫).sY'.appTop
          ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o)))).1.1 =
      FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O'
        (FractionRing (levelCoverTrue U 𝔫).E.O') o)
  he_gen_const : ∀ (c : CuspPUnramFin p 𝔫)
      (a : AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
          ((OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))))))
        ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
          ((OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))))),
    let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    have hz : (levelCoverTrue U 𝔫).sY' z = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')) := by
      change ((OC.chart c).section_ ≫ (levelCoverTrue U 𝔫).sY') _ = _
      rw [(OC.chart c).section_over]; rfl
    FormalQSeries.constCoeffHom (e_gen c a).1.1 =
      cuspGenericPointRingEquiv (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).sY' z hz
        (secCompletedEval (levelCoverTrue U 𝔫).sY' (OC.chart c).section_ (OC.chart c).section_over
          (Set.mem_range_self _) a)
  /-- Punctured formal map at closed point `ι_cl c : U_formal((OC.chart c).T) ⟶ H.U'`. -/
  ι_cl : ∀ c : CuspPUnramFin p 𝔫,
    (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
      H.U'.toScheme
  hι_cl : ∀ c : CuspPUnramFin p 𝔫,
    ι_cl c ≫ H.U'.ι =
      (formalPuncturedCusp (CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O')
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom ((e_cl c).toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c
  /-- Punctured formal map at generic point `ι_gen c : U_formal(T_gen c) ⟶ H.U'`. -/
  ι_gen : ∀ c : CuspPUnramFin p 𝔫,
    (formalPuncturedCusp (CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O'))
        (FormalRingQ0Lat.augIdeal (FractionRing (levelCoverTrue U 𝔫).E.O'))).toScheme ⟶
      H.U'.toScheme
  hι_gen : ∀ c : CuspPUnramFin p 𝔫,
    let z := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    ι_gen c ≫ H.U'.ι =
      (formalPuncturedCusp (CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O'))
          (FormalRingQ0Lat.augIdeal (FractionRing (levelCoverTrue U 𝔫).E.O'))).ι ≫
        Spec.map (CommRingCat.ofHom ((e_gen c).toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk z) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk z
  /-- Weight-1 formal Tate trivialization at closed and generic points. -/
  triv_cl : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback (ι_cl c)).obj H.ω ≅ InvertibleSheaf.trivial _
  triv_gen : ∀ c : CuspPUnramFin p 𝔫,
    (InvertibleSheaf.pullback (ι_gen c)).obj H.ω ≅ InvertibleSheaf.trivial _
  /-- `Stab_{H₁}` invariant lattice and unit-group data per cusp. -/
  Lat : CuspPUnramFin p 𝔫 → Submodule ℤ F
  hLat_le : ∀ c : CuspPUnramFin p 𝔫, Lat c ≤ (OC.chart c).L
  U_grp : CuspPUnramFin p 𝔫 → Subgroup (𝓞 F)ˣ
  hU_le : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U ≤ U_grp c
  hU_grp : ∀ c : CuspPUnramFin p 𝔫, U_grp c ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL_small : ∀ (c : CuspPUnramFin p 𝔫),
    ∀ u ∈ U_grp c, ∀ ν ∈ Lat c, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat c
  hUL_big : ∀ (c : CuspPUnramFin p 𝔫),
    ∀ u ∈ U_grp c, ∀ ν ∈ (OC.chart c).L, ((u : (𝓞 F)ˣ) : F) * ν ∈ (OC.chart c).L
  /-- `Stab_{H₁}`-invariant series in `CuspFormalRing` are precisely the `U_grp c`-invariant series
  supported on `Lat c`, at both closed and generic cusp points. -/
  hstab_ring_cl : ∀ (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c (levelCoverTrue U 𝔫).E.O'),
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspClosedPt_act_eq OC hfix) (e_cl c) (e_cl c) f = f) ↔
      (∀ u : U_grp c, FormalQSeries.smulUnit u.1 (hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ Lat c → f.1.1.coeff ν = 0)
  hstab_ring_gen : ∀ (c : CuspPUnramFin p 𝔫)
      (f : CuspFormalRing OC c (FractionRing (levelCoverTrue U 𝔫).E.O')),
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hfix) (e_gen c) (e_gen c) f = f) ↔
      (∀ u : U_grp c, FormalQSeries.smulUnit u.1 (hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ Lat c → f.1.1.coeff ν = 0)
  /-- Under `hpos`, `Stab_{H₁}` acts trivially on `triv_cl^{⊗ (2r+1)}` and `triv_gen^{⊗ (2r+1)}`. -/
  hcocycle_stab_cl : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
      (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart c).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hfix) (e_cl c) (e_cl c) x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hfix) (e_cl c) (e_cl c)
      let τ := formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (ι_cl c) (ι_cl c) τ
        (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspClosedPt_act_eq OC hfix)
          (levelCoverTrue U 𝔫).E.O' (e_cl c) (e_cl c) hconst (ι_cl c) (ι_cl c)
          (hι_cl c) (hι_cl c))
        (triv_cl c) (triv_cl c)) = 1
  hcocycle_stab_gen : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
      (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart c).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
            (cuspGenericPt_act_eq OC hfix) (e_gen c) (e_gen c) x) =
        FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x),
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
        (cuspGenericPt_act_eq OC hfix) (e_gen c) (e_gen c)
      let τ := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O')
        σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (ι_gen c) (ι_gen c) τ
        (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (cuspGenericPt_act_eq OC hfix)
          (FractionRing (levelCoverTrue U 𝔫).E.O') (e_gen c) (e_gen c) hconst
          (ι_gen c) (ι_gen c) (hι_gen c) (hι_gen c))
        (triv_gen c) (triv_gen c)) = 1
  /-- Under `hpos`, diamond transitions yield `cuspDiaBorelSign` on `triv_cl^{⊗ (2r+1)}` and
  `triv_gen^{⊗ (2r+1)}`. -/
  hcocycle_dia_cl : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (g : (levelCoverTrue U 𝔫).G)
      (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
            (cuspClosedPt_act_eq OC hsec_g) (e_cl c) (e_cl (cuspDiaAct p 𝔞 c)) x) =
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' x),
      let c' := cuspDiaAct p 𝔞 c
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspClosedPt_act_eq OC hsec_g) (e_cl c) (e_cl c')
      let τ := formalPuncturedCuspIsoOfRingEquiv (levelCoverTrue U 𝔫).E.O' σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g (ι_cl c) (ι_cl c') τ
        (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspClosedPt_act_eq OC hsec_g)
          (levelCoverTrue U 𝔫).E.O' (e_cl c) (e_cl c') hconst (ι_cl c) (ι_cl c')
          (hι_cl c) (hι_cl c'))
        (triv_cl c) (triv_cl c')) =
        puncturedCuspGlobalRingHom _ _
          (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
            (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c))
  hcocycle_dia_gen : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (g : (levelCoverTrue U 𝔫).G)
      (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_)
      (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
            (cuspGenericPt_act_eq OC hsec_g) (e_gen c) (e_gen (cuspDiaAct p 𝔞 c)) x) =
        FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x),
      let c' := cuspDiaAct p 𝔞 c
      let σ_T := formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
        (cuspGenericPt_act_eq OC hsec_g) (e_gen c) (e_gen c')
      let τ := formalPuncturedCuspIsoOfRingEquiv (FractionRing (levelCoverTrue U 𝔫).E.O')
        σ_T hconst
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g (ι_gen c) (ι_gen c') τ
        (formalPuncturedCuspIsoOfAut_comp_ι H g (cuspGenericPt_act_eq OC hsec_g)
          (FractionRing (levelCoverTrue U 𝔫).E.O') (e_gen c) (e_gen c') hconst
          (ι_gen c) (ι_gen c') (hι_gen c) (hι_gen c'))
        (triv_gen c) (triv_gen c')) =
        puncturedCuspGlobalRingHom _ _
          (FormalRingQ0Lat.constHom (FractionRing (levelCoverTrue U 𝔫).E.O')
            (algebraMap (levelCoverTrue U 𝔫).E.O' (FractionRing (levelCoverTrue U 𝔫).E.O')
              (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)))
  /-- Closed-point and generic-point `triv` agree on `constCoeffHom` of global sections over any
  open `W` containing `Set.range (OC.chart c).section_.base`. -/
  hconst_cl_gen : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
      (W : (levelCoverTrue U 𝔫).Y'.Opens)
      (hsecW : Set.range (OC.chart c).section_.base ⊆ (W : Set (levelCoverTrue U 𝔫).Y'))
      (s : Γ((TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj, H.U'.ι ⁻¹ᵁ W)),
      let s_cl := pullCuspFormalSeries H hg (hU_fin c) (hL_ne c) (levelCoverTrue U 𝔫).E.O'
        isIntegrallyClosed_formalRingQ0Lat_of_dvr
        (hsecW ⟨closedPoint (levelCoverTrue U 𝔫).E.O', (OC.chart c).section_closedPoint⟩)
        (e_cl c) (ι_cl c) (hι_cl c) (triv_cl c) (2 * r.1 + 1) s
      let s_gen := pullCuspFormalSeries H hg (hU_fin c) (hL_ne c)
        (FractionRing (levelCoverTrue U 𝔫).E.O') isIntegrallyClosed_formalRingQ0Lat_of_field
        (hsecW ⟨genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')), rfl⟩)
        (e_gen c) (ι_gen c) (hι_gen c) (triv_gen c) (2 * r.1 + 1) s
      FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') s_gen =
        algebraMap (levelCoverTrue U 𝔫).E.O' (FractionRing (levelCoverTrue U 𝔫).E.O')
          (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' s_cl)
  /-- Optional `G_dia`-invariant unit rescaling (e.g., `tateBOnlyBaseU₀`). -/
  u₀ : Fin H.m → CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ
  hu₀_dia : ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫),
    u₀ r (cuspDiaAct p 𝔞 c) = u₀ r c

end Interface

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
