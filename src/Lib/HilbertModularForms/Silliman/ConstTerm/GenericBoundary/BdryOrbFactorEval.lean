module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryOrbSignAndAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.LocalTrivTensor
import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryLocalEval
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FactorHomGerm

/-!
# Boundary Evaluation and Basic-Open `factorHom` Lemmas

Abstract helper lemmas (over free `S7LevelCoverInput` / `FormalCuspChartData` binders) for
boundary evaluation:
1. `bdryEvalO_htrivO₀_of_boundaryData_out`: pulls out `(w c : O') ^ q` at `c.1.out`.
2. `bdryEvalO_ofTateEval_mk`: localizes `bdryEvalO` to `V'` via `bdryLocalTrivUnit`
   and projects onto `(E hpos).factorHom r c`.
3. `factorHom_unitScale_qExp_eval_basicOpen`: evaluates `factorHom` of a unit-scaled `qExpTrue`
   on a basic open `V' = basicOpen a ≤ cuspOrbitV` by clearing a power of `a`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing MonoidalCategory NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section BdryOrbFactorEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}

omit [NumberField.IsTotallyReal F] [Fact p.Prime] in
theorem cuspPointwiseAct_eval_out {k : ℤ} {R : Type*} [CommRing R]
    (f : CuspPUnramFin p 𝔫 → R) (φ : C_pkSpace p k 𝔫 R) (c : CuspPUnramFin p 𝔫) :
    (cuspPointwiseAct k f φ).1 c.1.out = f c * φ.1 c.1.out := by
  classical
  have hm : mkAdelicCusp 𝔫 c.1.out = c.1 := Quotient.out_eq c.1
  have hc : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 := hm.symm ▸ c.2
  change (if h : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 then
    f ⟨mkAdelicCusp 𝔫 c.1.out, h⟩ * φ.1 c.1.out else 0) = _
  simp only [hc, ↓reduceDIte]
  exact congrArg (fun x ↦ f x * φ.1 c.1.out) (Subtype.ext hm)

theorem bdryEvalO_htrivO₀_of_boundaryData_out {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) H hpos)
    (w : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hw : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → w c₁ = w c₂)
    (hpos : HPosProp F p 𝔫) (q : ℕ) (r : Fin H.m)
    (s : Γ((TauCeti.tensorPow Q.toPow.toQuot.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤))
    (c : CuspPUnramFin p 𝔫) :
    (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E) hpos
        (htrivO₀_of_boundaryData U 𝔫 Q OC H E w hw) q r s).1 c.1.out =
      (w c : (levelCoverTrue U 𝔫).E.O') ^ q *
        (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E) hpos
          (htriv_bdry_any
            (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary
            Q.toPow.toQuot.ℒ_even) q r s).1 c.1.out := by
  let _ : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  have hren := bdryEvalO_htriv_renormalized
    (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E) (fun _ _ hne ↦ OC.hsep hne)
    (htriv_bdry_any
      (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H E).closedBoundary
      Q.toPow.toQuot.ℒ_even) w hw hpos q r s
  exact (congrArg (fun φ ↦ φ.1 c.1.out) hren).trans (cuspPointwiseAct_eval_out _ _ c)

omit [NumberField.IsTotallyReal F] [Fact p.Prime] in
private lemma bdryEvalO_gen_out_eq_of_proj {O : Type} [CommRing O] {Y : Scheme.{0}}
    (s_O : Y ⟶ Spec (.of O)) {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules) (k : ℤ)
    (φ_O : ℰ ⟶ (let _ := cuspBdryModule k CB.σ_O;
      cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)))
    (htriv : (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _)
    (c : CuspPUnramFin p 𝔫) (f_c : ℰ ⟶ cuspFactorSheaf sec c)
    (hproj : (let _ := cuspBdryModule k CB.σ_O; φ_O ≫ cuspSkyscraperProj k CB c) = f_c)
    (V' : Y.Opens) (hsecV' : Set.range (sec c).base ⊆ (V' : Set Y))
    (hpre : (⊤ : (Spec (.of O)).Opens) ≤ sec c ⁻¹ᵁ V')
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme)
    (q : ℕ) (s : Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ, ⊤)) :
    (bdryEvalO_gen s_O ℒ ℰ CB.iBdry_O CB.hiBdry_O CB.σ_O k φ_O htriv q s).1 c.1.out =
      (bdryLocalTrivUnit CB htriv c V' hsecV' eV' : O) ^ q *
        (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
          ((tilde (R := .of O) (ModuleCat.of O O)).presheaf.map (homOfLE hpre).op
            (f_c.app V' (localTrivSection V' ℒ ℰ eV' q s))) :=
  (bdryEvalO_gen_eval_out_eq_local s_O CB ℒ ℰ k φ_O htriv c V' hsecV' eV' q s).trans
    (congrArg (fun f : ℰ ⟶ cuspFactorSheaf sec c ↦
      (bdryLocalTrivUnit CB htriv c V' hsecV' eV' : O) ^ q *
        (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
          ((tilde (R := .of O) (ModuleCat.of O O)).presheaf.map (homOfLE hpre).op
            (f.app V' (localTrivSection V' ℒ ℰ eV' q s)))) hproj)

private lemma bdryEvalO_eq_gen_aux {P : PolarizationData F}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (hpos : HPosProp F p 𝔫)
    (htriv : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _) (q : ℕ) (r : Fin D.hodge.m) :
    bdryEvalO D hpos htriv q r =
      bdryEvalO_gen Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) D.closedBoundary.iBdry_O
        D.closedBoundary.hiBdry_O D.closedBoundary.σ_O (2 * r.1 + 1 : ℤ)
        (D.cuspMap.φ_O hpos r) htriv q := rfl

theorem bdryEvalO_ofTateEval_mk (P : PolarizationData F)
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY'))
    (hsec_over : ∀ c, sec c ≫ Q.sBase = 𝟙 (Spec (.of L.E.O')))
    (hsec_dia : ∀ (𝔞 : GlobalNumberFields.idealsPrimeTo (narrowRayModulus 𝔫))
      (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        sec ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (H : S7HodgeSheafOData L Q)
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData
      (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia) H hpos)
    (htriv : (InvertibleSheaf.pullback
        (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia).iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (hpos : HPosProp F p 𝔫) (c : CuspPUnramFin p 𝔫)
    (V' : (quotient L.σY').Opens)
    (hsecV' : Set.range (sec c).base ⊆ (V' : Set (quotient L.σY')))
    (hpreV' : (⊤ : (Spec (.of L.E.O')).Opens) ≤ sec c ⁻¹ᵁ V')
    (eV' : (InvertibleSheaf.pullback V'.ι).obj Q.ℒ_even ≅ InvertibleSheaf.trivial V'.toScheme)
    (q : ℕ) (r : Fin H.m) (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    (bdryEvalO ⟨sec, hsec_over, hsec_dia, H, S7TateConstTermEvalData.toS7CuspMapOInput P E⟩
        hpos htriv q r s).1 c.1.out =
      (bdryLocalTrivUnit (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia)
          htriv c V' hsecV' eV' : L.E.O') ^ q *
        (tilde.isoTop (R := .of L.E.O') (ModuleCat.of L.E.O' L.E.O')).inv.hom
          ((tilde (R := .of L.E.O') (ModuleCat.of L.E.O' L.E.O')).presheaf.map (homOfLE hpreV').op
            (((E hpos).factorHom r c).app V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s))) := by
  have h0 : bdryEvalO ⟨sec, hsec_over, hsec_dia, H, S7TateConstTermEvalData.toS7CuspMapOInput P E⟩
        hpos htriv q r =
      bdryEvalO_gen Q.sBase Q.ℒ_even (H.ℰ_O r)
        (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia).iBdry_O
        (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia).hiBdry_O
        (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia).σ_O (2 * r.1 + 1 : ℤ)
        ((S7TateConstTermEvalData.toS7CuspMapOInput P E).φ_O hpos r) htriv q :=
    bdryEvalO_eq_gen_aux ⟨sec, hsec_over, hsec_dia, H, S7TateConstTermEvalData.toS7CuspMapOInput P E⟩
      hpos htriv q r
  exact (congrArg (fun f ↦ (f s).1 c.1.out) h0).trans
    (bdryEvalO_gen_out_eq_of_proj Q.sBase (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia)
      Q.ℒ_even (H.ℰ_O r) (2 * r.1 + 1 : ℤ)
      ((S7TateConstTermEvalData.toS7CuspMapOInput P E).φ_O hpos r) htriv c ((E hpos).factorHom r c)
      (S7TateConstTermEvalData.toS7CuspMapOInput_comp_proj P E hpos r c) V' hsecV' hpreV' eV' q s)

omit [NumberField.IsTotallyReal F] [Fact p.Prime] in
private lemma cuspFactor_eval_basicOpen_smul {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V V' : Y.Opens} (hV : IsAffineOpen V) (hV'V : V' ≤ V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y))
    (hpreV : (⊤ : (Spec (.of O)).Opens) ≤ sec ⁻¹ᵁ V)
    (hpreV' : (⊤ : (Spec (.of O)).Opens) ≤ sec ⁻¹ᵁ V')
    (ℰ : Y.Modules) (f : ℰ ⟶ (pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O)))
    (a : Γ(Y, V)) (n : ℕ) (t : Γ(ℰ, V')) (t₀ : Γ(ℰ, V)) (y : O)
    (ht₀ : Y.presheaf.map (homOfLE hV'V).op a ^ n • t = ℰ.presheaf.map (homOfLE hV'V).op t₀)
    (hfV : f.app V t₀ = tilde.toOpen (R := .of O) (ModuleCat.of O O) (sec ⁻¹ᵁ V) y) :
    sectionAffineRingHom sec hV hsecV a ^ n *
        (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
          ((tilde (R := .of O) (ModuleCat.of O O)).presheaf.map (homOfLE hpreV').op (f.app V' t)) =
      y := by
  let NO := tilde (R := .of O) (ModuleCat.of O O)
  let α : O := sectionAffineRingHom sec hV hsecV a
  have hres_a : (Spec (.of O)).presheaf.map (homOfLE hpreV').op
      (sec.app V' (Y.presheaf.map (homOfLE hV'V).op a ^ n)) =
      (Scheme.ΓSpecIso (.of O)).inv (α ^ n) := by
    rw [map_pow, map_pow, map_pow]; congr 1
    have hnat := ConcreteCategory.congr_hom (sec.naturality (homOfLE hV'V).op) a
    change (Spec (.of O)).presheaf.map (homOfLE hpreV').op
      ((Y.presheaf.map (homOfLE hV'V).op ≫ sec.app V') a) = _
    rw [hnat, ← ConcreteCategory.comp_apply, Category.assoc, ← (Spec (.of O)).presheaf.map_comp]
    exact sec_res_app_eq_sectionAffineRingHom sec hV hsecV hpreV a
  have hsm_no : NO.presheaf.map (homOfLE hpreV').op
      (f.app V' (Y.presheaf.map (homOfLE hV'V).op a ^ n • t)) =
      (Scheme.ΓSpecIso (.of O)).inv (α ^ n) •
        NO.presheaf.map (homOfLE hpreV').op (f.app V' t) := by
    rw [Scheme.Modules.Hom.app_smul]
    let w : Γ(NO, sec ⁻¹ᵁ V') := f.app V' t
    exact (PresheafOfModules.map_smul NO.val (homOfLE hpreV').op (sec.app V' _) w).trans
      (congrArg (fun r : Γ(Spec (.of O), ⊤) ↦ r • NO.presheaf.map (homOfLE hpreV').op w) hres_a)
  have hSpec := Scheme.Modules.smul_Spec_def (M := NO) (U := ⊤) (α ^ n)
    (NO.presheaf.map (homOfLE hpreV').op (f.app V' t))
  rw [show (Spec (.of O)).presheaf.map (⊤ : (Spec (.of O)).Opens).leTop.op = 𝟙 _ from
      (Spec (.of O)).presheaf.map_id _, ConcreteCategory.id_apply] at hSpec
  have hmul_inv : α ^ n * (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
      (NO.presheaf.map (homOfLE hpreV').op (f.app V' t)) =
      (tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom
        (NO.presheaf.map (homOfLE hpreV').op
          (f.app V' (Y.presheaf.map (homOfLE hV'V).op a ^ n • t))) := by
    rw [hsm_no, ← hSpec]
    exact ((tilde.isoTop (R := .of O) (ModuleCat.of O O)).inv.hom.map_smul _ _).symm
  rw [hmul_inv, ht₀]
  have hnat_f := PresheafOfModules.naturality_apply f.val (homOfLE hV'V).op t₀
  have hstep1 : NO.presheaf.map (homOfLE hpreV').op
      (f.app V' (ℰ.presheaf.map (homOfLE hV'V).op t₀)) =
      NO.presheaf.map (homOfLE hpreV).op (f.app V t₀) :=
    (congrArg (NO.presheaf.map (homOfLE hpreV').op) hnat_f).trans
      (NO.presheaf.map_comp_apply _ _ _).symm
  have hto : NO.presheaf.map (homOfLE hpreV).op
      (tilde.toOpen (R := .of O) (ModuleCat.of O O) (sec ⁻¹ᵁ V) y) =
      tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤ y :=
    ConcreteCategory.congr_hom (tilde.toOpen_res (R := .of O) (ModuleCat.of O O)
      (sec ⁻¹ᵁ V) ⊤ (homOfLE hpreV)) y
  refine (congrArg (tilde.isoTop _).inv.hom
    (hstep1.trans ((congrArg (NO.presheaf.map (homOfLE hpreV).op) hfV).trans hto))).trans ?_
  exact ConcreteCategory.congr_hom (tilde.isoTop (R := .of O) (ModuleCat.of O O)).hom_inv_id y

private lemma hartogs_puncturedCuspGlobalRingHom_aux (hg : 2 ≤ Module.finrank ℚ F)
    {L_q : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_q ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} [U_grp.FiniteIndex]
    {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L_q, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_q}
    (hL_ne : L_q ≠ ⊥) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O)]
    [IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O)]
    [IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O)]
    (t : FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) :
    ((puncturedCuspToSpecSections (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O)
        (FormalRingQ0Lat.augIdeal O)).trans
      (formalPuncturedCusp_sectionsEquiv hg hL_ne O))
        (puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal O) t) = t :=
  hartogs_comp_puncturedCuspGlobalRingHom _ _
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) t

private lemma pullCuspFormalSeries_eval_res_smul
    {L : S7LevelCoverInput p F 𝔫} [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    {Q_m : S7QuotientProjModel L} (H_m : S7HodgeSheafOData L Q_m)
    (D_c : FormalCuspChartData (F := F) L.E.O' L.sY')
    [D_c.U.FiniteIndex] (hg : 2 ≤ Module.finrank ℚ F) (hL_ne : D_c.L ≠ ⊥)
    [IsDomain D_c.T] [IsNoetherianRing D_c.T] [IsIntegrallyClosed D_c.T]
    (r : Fin H_m.m) {V V' : (quotient L.σY').Opens} (hV : IsAffineOpen V) (hV'V : V' ≤ V)
    (hsecV : Set.range (D_c.section_ ≫ projection L.σY' Q_m.hσ).base ⊆ (V : Set (quotient L.σY')))
    (hcW : D_c.c ∈ projection L.σY' Q_m.hσ ⁻¹ᵁ V)
    (hcW' : D_c.c ∈ projection L.σY' Q_m.hσ ⁻¹ᵁ V')
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk D_c.c)) (L.Y'.presheaf.stalk D_c.c) ≃+*
      D_c.T)
    (he_lift : e.toRingHom = formalRingQ0LatAdicLiftHom D_c.ψ)
    (ι_z : (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶
      H_m.U'.toScheme)
    (hι_z : ι_z ≫ H_m.U'.ι =
      (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk D_c.c) _))) ≫
        L.Y'.fromSpecStalk D_c.c)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H_m.ω ≅ InvertibleSheaf.trivial _)
    (a : Γ(quotient L.σY', V)) (n : ℕ) (t : Γ(H_m.ℰ_O r, V')) (t₀ : Γ(H_m.ℰ_O r, V))
    (ht₀ : (quotient L.σY').presheaf.map (homOfLE hV'V).op a ^ n • t =
      (H_m.ℰ_O r).presheaf.map (homOfLE hV'V).op t₀) :
    sectionAffineRingHom (D_c.section_ ≫ projection L.σY' Q_m.hσ) hV hsecV a ^ n *
        FormalRingQ0Lat.constCoeffHom L.E.O'
          (pullCuspFormalSeries H_m hg inferInstance hL_ne L.E.O' inferInstance hcW' e ι_z hι_z
            triv_z (2 * r.1 + 1) (pullHodgeSection H_m r V' t)) =
      FormalRingQ0Lat.constCoeffHom L.E.O'
        (pullCuspFormalSeries H_m hg inferInstance hL_ne L.E.O' inferInstance hcW e ι_z hι_z
          triv_z (2 * r.1 + 1) (pullHodgeSection H_m r V t₀)) := by
  let π := projection L.σY' Q_m.hσ
  have hsm_t : FormalRingQ0Lat.constCoeffHom L.E.O'
      (pullCuspFormalSeries H_m hg inferInstance hL_ne L.E.O' inferInstance hcW' e ι_z hι_z
        triv_z (2 * r.1 + 1)
        (pullHodgeSection H_m r V' ((quotient L.σY').presheaf.map (homOfLE hV'V).op a ^ n • t))) =
      sectionAffineRingHom (D_c.section_ ≫ π) hV hsecV a ^ n *
        FormalRingQ0Lat.constCoeffHom L.E.O'
          (pullCuspFormalSeries H_m hg inferInstance hL_ne L.E.O' inferInstance hcW' e ι_z hι_z
            triv_z (2 * r.1 + 1) (pullHodgeSection H_m r V' t)) := by
    rw [pullHodgeSection_smul]
    dsimp only [pullCuspFormalSeries]
    rw [pullCuspSection_smul, map_mul, hartogs_puncturedCuspGlobalRingHom_aux hg hL_ne L.E.O',
      map_mul]
    congr 1
    change FormalRingQ0Lat.constCoeffHom L.E.O' (e.toRingHom (AdicCompletion.of _ _ _)) = _
    rw [he_lift, formalRingQ0LatAdicLiftHom_of]
    have hgerm : L.Y'.presheaf.germ (π ⁻¹ᵁ V') D_c.c hcW'
        (π.app V' ((quotient L.σY').presheaf.map (homOfLE hV'V).op a ^ n)) =
        L.Y'.presheaf.germ (π ⁻¹ᵁ V) D_c.c hcW (π.app V (a ^ n)) := by
      have hnat := ConcreteCategory.congr_hom (π.naturality (homOfLE hV'V).op) (a ^ n)
      rw [← map_pow]
      exact (congrArg (L.Y'.presheaf.germ (π ⁻¹ᵁ V') D_c.c hcW') hnat).trans
        (L.Y'.presheaf.germ_res_apply _ D_c.c hcW' _)
    change D_c.evalStalkHom _ = _
    rw [hgerm, ← map_pow]
    exact cuspChart_evalStalkHom_pullback D_c π hV hsecV hcW (a ^ n)
  refine hsm_t.symm.trans ?_
  rw [ht₀, pullHodgeSection_res H_m r hV'V t₀]
  dsimp only [pullCuspFormalSeries]
  refine congrArg (fun x ↦ FormalRingQ0Lat.constCoeffHom L.E.O'
    (((puncturedCuspToSpecSections D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).trans
      (formalPuncturedCusp_sectionsEquiv hg hL_ne L.E.O')) x)) ?_
  have hpreU' : (⊤ : (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme.Opens) ≤
      ι_z ⁻¹ᵁ (H_m.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V')) := fun z _ ↦ by
    have hz := congrArg (fun f : (formalPuncturedCusp D_c.T _).toScheme ⟶ L.Y' ↦ f z) hι_z
    have hmem := range_adicCompletion_fromSpecStalk_subset D_c.c (π ⁻¹ᵁ V') hcW'
      D_c.T e (formalPuncturedCusp _ _).ι ⟨z, rfl⟩
    change H_m.U'.ι (ι_z z) ∈ (π ⁻¹ᵁ V' : Set L.Y')
    exact hz.symm ▸ hmem
  have hpreU : (⊤ : (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme.Opens) ≤
      ι_z ⁻¹ᵁ (H_m.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V)) := fun z hz ↦ hV'V (hpreU' hz)
  rw [pullCuspSection_eq_pullbackSectionsLE H_m hcW' e ι_z hι_z triv_z (2 * r.1 + 1) hpreU',
    pullCuspSection_eq_pullbackSectionsLE H_m hcW e ι_z hι_z triv_z (2 * r.1 + 1) hpreU,
    Scheme.Hom.pullbackSectionsLE_map]

theorem factorHom_unitScale_qExp_eval_basicOpen
    [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot)
    (D_in : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (u₀ : Fin H.m → CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).E.O'ˣ)
    (hu₀ : ∀ r 𝔞 c, u₀ r (cuspDiaAct p 𝔞 c) = u₀ r c)
    (hpos : HPosProp F p 𝔫) (r : Fin H.m) (c₀ : CuspPUnramFin p 𝔫)
    (a : Γ(quotient (levelCoverTrue U 𝔫).σY', cuspOrbitV U 𝔫 Q OC ⟦c₀⟧))
    (ha : OC.toMultiCuspTateModel.sec c₀ (closedPoint (levelCoverTrue U 𝔫).E.O') ∈
      (quotient (levelCoverTrue U 𝔫).σY').basicOpen a)
    (hpreV' : (⊤ : (Spec (.of (levelCoverTrue U 𝔫).E.O')).Opens) ≤
      OC.toMultiCuspTateModel.sec c₀ ⁻¹ᵁ (quotient (levelCoverTrue U 𝔫).σY').basicOpen a)
    (hcW' : (OC.chart c₀).c ∈ projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ
      (quotient (levelCoverTrue U 𝔫).σY').basicOpen a)
    [(OC.chart c₀).U.FiniteIndex] [IsDomain (OC.chart c₀).T]
    [IsNoetherianRing (OC.chart c₀).T] [IsIntegrallyClosed (OC.chart c₀).T]
    (t : Γ(H.ℰ_O r, (quotient (levelCoverTrue U 𝔫).σY').basicOpen a)) :
    (tilde.isoTop (R := .of (levelCoverTrue U 𝔫).E.O')
        (ModuleCat.of (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).E.O')).inv.hom
        ((tilde (R := .of (levelCoverTrue U 𝔫).E.O')
          (ModuleCat.of (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).E.O')).presheaf.map
          (homOfLE hpreV').op
          ((((mkTrueTateQExpInput D_in hpos).toRawEvalData.unitScale u₀ hu₀).factorHom r c₀).app
            ((quotient (levelCoverTrue U 𝔫).σY').basicOpen a) t)) =
      (u₀ r c₀ : (levelCoverTrue U 𝔫).E.O') *
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (pullCuspFormalSeries H D_in.hg (D_in.hU_fin c₀) (D_in.hL_ne c₀)
            (levelCoverTrue U 𝔫).E.O' isIntegrallyClosed_formalRingQ0Lat_of_dvr hcW'
            (D_in.e_cl c₀) (D_in.ι_cl c₀) (D_in.hι_cl c₀) (D_in.triv_cl c₀) (2 * r.1 + 1)
            (pullHodgeSection H r ((quotient (levelCoverTrue U 𝔫).σY').basicOpen a) t)) := by
  have hV : IsAffineOpen (cuspOrbitV U 𝔫 Q OC ⟦c₀⟧) := isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦c₀⟧
  have hV'V : (quotient (levelCoverTrue U 𝔫).σY').basicOpen a ≤ cuspOrbitV U 𝔫 Q OC ⟦c₀⟧ :=
    (quotient (levelCoverTrue U 𝔫).σY').basicOpen_le a
  have hsecV : Set.range (OC.toMultiCuspTateModel.sec c₀).base ⊆
      (cuspOrbitV U 𝔫 Q OC ⟦c₀⟧ : Set (quotient (levelCoverTrue U 𝔫).σY')) :=
    range_sec_subset_cuspOrbitV U 𝔫 Q OC c₀
  have hpreV : (⊤ : (Spec (.of (levelCoverTrue U 𝔫).E.O')).Opens) ≤
      OC.toMultiCuspTateModel.sec c₀ ⁻¹ᵁ cuspOrbitV U 𝔫 Q OC ⟦c₀⟧ := fun z _ ↦ hsecV ⟨z, rfl⟩
  obtain ⟨n, t₀, ht₀⟩ := (H.ℰ_O r).exists_pow_smul_eq_map hV a rfl hV'V t
  have hα : IsUnit (sectionAffineRingHom (OC.toMultiCuspTateModel.sec c₀) hV hsecV a ^ n) :=
    (isUnit_sectionAffineRingHom_of_mem_basicOpen (OC.toMultiCuspTateModel.sec c₀)
      hV hsecV a ha).pow n
  let E_r := (mkTrueTateQExpInput D_in hpos).toRawEvalData.unitScale u₀ hu₀
  refine hα.mul_left_cancel ?_
  have hLHS := cuspFactor_eval_basicOpen_smul (Y := quotient (levelCoverTrue U 𝔫).σY')
    (OC.toMultiCuspTateModel.sec c₀) hV hV'V hsecV
    hpreV hpreV' (H.ℰ_O r) (E_r.factorHom r c₀) a n t t₀ (E_r.ev r c₀ t₀) ht₀
    (homToCuspFactor_of_affineEval_app (Y := quotient (levelCoverTrue U 𝔫).σY')
      (OC.toMultiCuspTateModel.sec c₀) hV hsecV (H.ℰ_O r) (E_r.ev r c₀) t₀)
  have hRHS := (mul_left_comm _ (u₀ r c₀ : (levelCoverTrue U 𝔫).E.O') _).trans
    (congrArg ((u₀ r c₀ : (levelCoverTrue U 𝔫).E.O') * ·)
      (pullCuspFormalSeries_eval_res_smul H (OC.chart c₀) D_in.hg (D_in.hL_ne c₀) r hV hV'V
        (range_chart_sec_subset_cuspOrbitV OC c₀) (cuspClosedPt_mem_preimage_orbitV OC c₀) hcW'
        (D_in.e_cl c₀) (D_in.he_cl_lift c₀) (D_in.ι_cl c₀) (D_in.hι_cl c₀) (D_in.triv_cl c₀)
        a n t t₀ ht₀))
  exact hLHS.trans hRHS.symm

end BdryOrbFactorEval

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
