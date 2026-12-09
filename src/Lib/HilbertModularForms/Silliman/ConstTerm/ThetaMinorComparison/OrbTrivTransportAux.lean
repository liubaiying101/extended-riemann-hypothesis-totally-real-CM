module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.TateAndAnalyticGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.OrbitComplexCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.FormalTrivEval
import Mathlib.Tactic.HaveI

/-!
# Orbit Trivialization Transport Helpers

Abstract lemmas parameterized over `(U, H_lin, pkgHT, OC, B_orb, hL_ne_orb,
hU_fin_orb, hbdry, ι_orb)` so `OrbTrivTransport.lean` instantiates them on `mkTrueSetup`,
`oc_unconditional`, and `pkgHT_unconditional` without unfolding concrete setups.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open CuspMap BoundaryFrame MultiCusp OrbitCover
open CuspBridge AnalyticFrame OrbitChartAssembly TateEval
  Assembly OrbitCocycleAssembly StabilizerCocycle
  FormalCusp FormalCuspFraction SiegelAlgebraicity HodgeLinearization.Inst
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section Helpers

private lemma cast_heq {α : Type*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by cases h; rfl

private lemma cast_quot_mk_out {α : Type*} {s : Setoid α} {P : Quotient s → Type*}
    (f : ∀ q : Quotient s, P ⟦Quotient.out q⟧) (q : Quotient s) :
    (Quotient.out_eq (⟦Quotient.out q⟧ : Quotient s) ▸ f ⟦Quotient.out q⟧ :
        P ⟦Quotient.out q⟧) = f q := by
  have h1 : HEq ((fun q' : Quotient s ↦ (Quotient.out_eq q' ▸ f q' : P q')) ⟦Quotient.out q⟧)
      ((fun q' : Quotient s ↦ (Quotient.out_eq q' ▸ f q' : P q')) q) := by
    rw [Quotient.out_eq q]
  exact eq_of_heq (h1.trans (cast_heq (Quotient.out_eq q) (f q)))

private lemma eqToIso_trans_symm_cancel {C : Type*} [Category C] {α : Type*} (F : α → C)
    {a b : α} (h : a = b) {Y : C} (e : F a ≅ Y) :
    e = eqToIso (congrArg F h) ≪≫ (eqToIso (congrArg F h.symm) ≪≫ e) := by
  subst h; simp

private lemma eqToIso_trans_cancel {C : Type*} [Category C] {α : Type*} (F : α → C)
    {a b d : α} (h₁ : a = b) (h₂ : b = d) (h₃ : a = d) {Y : C} (e : F d ≅ Y) :
    eqToIso (congrArg F h₁) ≪≫ (eqToIso (congrArg F h₂) ≪≫ e) =
      eqToIso (congrArg F h₃) ≪≫ e := by
  subst h₁; subst h₂; simp

private lemma tateQExp_congr {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
    {I : Ideal T} (D₁ D₂ : FormalTateHodgeTriv ω T I) (hι : D₁.ι = D₂.ι)
    (htriv : D₁.triv =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hι) ≪≫ D₂.triv)
    (hcodim₁ hcodim₂ : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    (k : ℕ) (U : X.Opens) (hU₁ : ⊤ ≤ D₁.ι ⁻¹ᵁ U) (hU₂ : ⊤ ≤ D₂.ι ⁻¹ᵁ U)
    (t : Γ((TauCeti.tensorPow ω k).obj, U)) :
    D₁.tateQExp hcodim₁ k U hU₁ t = D₂.tateQExp hcodim₂ k U hU₂ t := by
  cases D₁; cases D₂; dsimp only at hι htriv; subst hι
  simp only [eqToIso_refl, Iso.refl_trans] at htriv; subst htriv; rfl

private lemma pullback_comp_id_inv_cancel {U' Z : Scheme.{0}} (ι : Z ⟶ U')
    {f : U' ⟶ U'} (hf : f = 𝟙 U') (hι : ι = ι ≫ f) (ℳ : U'.Modules) :
    (Scheme.Modules.pullbackCongr hι).hom.app ℳ ≫
      (Scheme.Modules.pullbackComp ι f).inv.app ℳ ≫
      (Scheme.Modules.pullback ι).map
        ((Scheme.Modules.pullbackCongr hf).hom.app ℳ ≫
          (Scheme.Modules.pullbackId U').hom.app ℳ) = 𝟙 _ := by
  subst hf
  have hpc : (Scheme.Modules.pullbackCongr (rfl : 𝟙 U' = 𝟙 U')).hom.app ℳ = 𝟙 _ := rfl
  rw [hpc, Category.id_comp, Scheme.Modules.pseudofunctor_left_unitality_app ι ℳ]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl]

private lemma trivialUnitSmulIso_one {Z : Scheme.{0}} :
    trivialUnitSmulIso (1 : Γ(Z, ⊤)ˣ) = Iso.refl _ := by
  apply Iso.ext; apply ObjectProperty.hom_ext
  dsimp only [trivialUnitSmulIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
  rw [Units.val_one, Scheme.Modules.globalSectionsSmul_one]
  have h1 : 𝟙 (𝟙_ Z.Modules) ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).inv.hom =
      (InvertibleSheaf.trivialIsoTensorUnit Z).inv.hom := Category.id_comp _
  rw [h1]
  exact congrArg (·.hom) (InvertibleSheaf.trivialIsoTensorUnit Z).hom_inv_id

private lemma eqToHom_pullback_hom {U' Z : Scheme.{0}} {f₁ f₂ : Z ⟶ U'} (h : f₁ = f₂)
    (ω : InvertibleSheaf U') :
    (eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) h)).hom =
      (Scheme.Modules.pullbackCongr h).hom.app ω.obj := by
  subst h; simp only [eqToHom_refl, Scheme.Modules.pullbackCongr, eqToIso.hom]; rfl

private lemma transportTriv_one_one {U' Z : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj)
    {s : G} (hs : s = 1) (ι₁ ι₂ : Z ⟶ U') (hι : ι₂ = ι₁ ≫ (σU s⁻¹).asIso.hom)
    (hι_eq : ι₂ = ι₁) (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z)
    {u : Γ(Z, ⊤)ˣ} (hu : u.val = 1) :
    transportTriv lin s ι₁ ι₂ hι triv₁ u =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hι_eq) ≪≫ triv₁ := by
  subst hs; subst hι_eq
  have hu1 : u = 1 := Units.ext hu; subst hu1
  have : IsIso (lin.β 1) := isIso_lin_β lin 1
  let e1 : (InvertibleSheaf.pullback ι₂).obj ω ⟶
      (InvertibleSheaf.pullback (ι₂ ≫ (σU (1 : G)⁻¹).asIso.hom)).obj ω :=
    eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hι)
  let β_iso : (InvertibleSheaf.pullback (σU (1 : G)⁻¹).asIso.hom).obj ω ≅ ω :=
    (SheafOfModules.isInvertible U').ι.preimageIso
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ ω) ≪≫ asIso (lin.β 1))
  have hβ : β_iso.hom.hom = lin.β 1 := by
    change ((SheafOfModules.isInvertible U').ι.map β_iso.hom) = lin.β 1
    rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, eqToIso.hom, asIso_hom]
    exact Category.id_comp _
  have h_inv : ((InvertibleSheaf.pullbackComp ι₂ (σU (1 : G)⁻¹).asIso.hom).inv.app ω).hom =
      (Scheme.Modules.pullbackComp ι₂ (σU (1 : G)⁻¹).asIso.hom).inv.app ω.obj := by
    rw [InvertibleSheaf.pullbackComp_inv_app_hom]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have h_map : ((InvertibleSheaf.pullback ι₂).map β_iso.hom).hom =
      (Scheme.Modules.pullback ι₂).map (lin.β 1) := by
    rw [InvertibleSheaf.pullback_map, ← hβ]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hpref : e1.hom ≫ ((InvertibleSheaf.pullbackComp ι₂ (σU (1 : G)⁻¹).asIso.hom).inv.app ω).hom ≫
      ((InvertibleSheaf.pullback ι₂).map β_iso.hom).hom = 𝟙 _ := by
    rw [eqToHom_pullback_hom hι ω, h_inv, h_map, lin.hβ_one]
    exact pullback_comp_id_inv_cancel ι₂ (aut_inv_one_hom σU) hι ω.obj
  have htriv1 : (trivialUnitSmulIso (1⁻¹ : Γ(Z, ⊤)ˣ)).hom.hom = 𝟙 _ := by
    rw [inv_one, trivialUnitSmulIso_one]; rfl
  apply Iso.ext; apply ObjectProperty.hom_ext
  change e1.hom ≫ ((InvertibleSheaf.pullbackComp ι₂ (σU (1 : G)⁻¹).asIso.hom).inv.app ω).hom ≫
      ((InvertibleSheaf.pullback ι₂).map β_iso.hom).hom ≫ triv₁.hom.hom ≫
      (trivialUnitSmulIso (1⁻¹ : Γ(Z, ⊤)ˣ)).hom.hom = (𝟙 _ ≫ triv₁.hom).hom
  rw [htriv1, Category.comp_id, ← Category.assoc, ← Category.assoc, Category.assoc e1.hom, hpref]
  exact (Category.id_comp _).trans (Category.id_comp _).symm

private lemma hasConvCuspSection_congr_idx {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O'] (hg : 2 ≤ Module.finrank ℚ F)
    {ι_idx : Type*} (C : ι_idx → FormalCuspChartData (F := F) L.E.O' L.sY')
    (B : ∀ i, CompletedStalkHFracBundle (C i)) (hL : ∀ i, (C i).L ≠ ⊥) (hU : ∀ i, (C i).U.FiniteIndex)
    (ι : ∀ i, (formalPuncturedCusp (C i).T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι : ∀ i, ι i ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      ((B i).e_cl.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk (C i).c) _))) ≫
      L.Y'.fromSpecStalk (C i).c)
    (triv : ∀ i, (InvertibleSheaf.pullback (ι i)).obj H.ω ≅ InvertibleSheaf.trivial _)
    (φO : L.E.O' →+* ℂ) (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ H.U'.toScheme))
    (t₁ : ∀ τ, (InvertibleSheaf.pullback (η τ)).obj H.ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (k : ℕ) {i₁ i₂ : ι_idx} (hi : i₁ = i₂)
    (h : hasConvCuspSection H hg (C i₁) (B i₁) (hL i₁) (hU i₁) (ι i₁) (hι i₁) (triv i₁) φO η t₁ k) :
    hasConvCuspSection H hg (C i₂) (B i₂) (hL i₂) (hU i₂) (ι i₂) (hι i₂) (triv i₂) φO η t₁ k := by
  subst hi; exact h

end Helpers

section AbstractOrbTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {𝔫 : (Ideal (𝓞 F))⁰} {hg : 2 ≤ Module.finrank ℚ F}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  {B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q)}
  (hL_ne_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), (OC.chartOrb q).L ≠ ⊥)
  (hU_fin_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), (OC.chartOrb q).U.FiniteIndex)
  (hbdry : ∀ c (y : (levelCoverTrue U 𝔫).Y'),
    y ∉ levelCoverTrueAbelianOpen U 𝔫 → y ⤳ (OC.chart c).c →
      y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
  (hstep : OC.cuspStepG = cuspStepG U 𝔫)
  (ι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    (formalPuncturedCusp (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
    (hodgeOfPkg pkgHT).U'.toScheme)
  (hι_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
    ι_orb q ≫ (levelCoverTrueAbelianOpen U 𝔫).ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
        ((orbitEmbeddedBundle OC B_orb q).e_cl.toRingHom.comp
          (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk
            (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c) _))) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk
          (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q)).c)

include hstep hι_orb in
lemma ι_cl_out_eq_ι_orb_abs (q : Quotient (cuspDiaSetoid p 𝔫)) :
    let c := Quotient.out q
    letI := hU_fin_of_orbitChart OC hU_fin_orb c
    (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).puncturedClosedMor hg
        (hL_ne_of_orbitChart OC hL_ne_orb c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry c) =
      ι_orb ⟦c⟧ := by
  let c := Quotient.out q; let _ := hU_fin_of_orbitChart OC hU_fin_orb c
  let ι_cl := (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).puncturedClosedMor hg
    (hL_ne_of_orbitChart OC hL_ne_orb c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry c)
  have hι_cl := (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).puncturedClosedMor_comp hg
    (hL_ne_of_orbitChart OC hL_ne_orb c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry c)
  have hst := ι_cl_eq_ι_orb_comp_step (H := hodgeOfPkg pkgHT) OC B_orb c
    (ι_orb ⟦c⟧) (hι_orb ⟦c⟧) ι_cl hι_cl
  have h1 : OC.cuspStepG c = 1 := by rw [hstep]; exact cuspStepG_out U 𝔫 q
  have hact : (restrictAction (levelCoverTrue U 𝔫).σY'
      (hodgeOfPkg pkgHT).hU'_inv (OC.cuspStepG c)⁻¹⁻¹).asIso.hom = 𝟙 _ := by
    rw [h1, inv_one, inv_one, map_one]; rfl
  rw [hact] at hst; exact hst.trans (Category.comp_id _)

section WithFamily
variable (D : ∀ c : CuspPUnramFin p 𝔫,
    FormalTateHodgeTriv (hodgeOfPkg pkgHT).ω (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'))
  (hD : ∀ c : CuspPUnramFin p 𝔫,
    letI := hU_fin_of_orbitChart OC hU_fin_orb c
    (D c).ι = (completedStalkHFracBundle_trueCover_of_orbit OC B_orb c).puncturedClosedMor hg
      (hL_ne_of_orbitChart OC hL_ne_orb c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry c))

include hstep hι_orb in
def trivOrbOfCusp_abs (q : Quotient (cuspDiaSetoid p 𝔫)) :
    (InvertibleSheaf.pullback (ι_orb q)).obj (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _ :=
  Quotient.out_eq q ▸
    (eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (hodgeOfPkg pkgHT).ω)
      ((hD (Quotient.out q)).trans
        (ι_cl_out_eq_ι_orb_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb q)).symm) ≪≫
      (D (Quotient.out q)).triv)

include hstep hι_orb in
lemma trivOrbOfCusp_abs_mk_out (q : Quotient (cuspDiaSetoid p 𝔫)) :
    trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD ⟦Quotient.out q⟧ =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (hodgeOfPkg pkgHT).ω)
        ((hD (Quotient.out q)).trans
          (ι_cl_out_eq_ι_orb_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb q)).symm) ≪≫
        (D (Quotient.out q)).triv := by
  dsimp only [trivOrbOfCusp_abs]
  exact cast_quot_mk_out (P := fun q' ↦ (InvertibleSheaf.pullback (ι_orb q')).obj
    (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)
    (fun q' ↦ eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (hodgeOfPkg pkgHT).ω)
      ((hD (Quotient.out q')).trans
        (ι_cl_out_eq_ι_orb_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb q')).symm) ≪≫
      (D (Quotient.out q')).triv) q

include hstep hι_orb in
lemma tateQExp_out_eq_pullCuspFormalSeries_abs (q : Quotient (cuspDiaSetoid p 𝔫))
    (hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x)
    (k : ℕ) (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)) :
    let c := Quotient.out q
    letI := hU_fin_of_orbitChart OC hU_fin_orb c
    letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart c).T :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg (hL_ne_of_orbitChart OC hL_ne_orb c) _
    letI : IsIntegrallyClosed (OC.chart c).T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
    (D c).tateQExp hcodim k ⊤ le_top t =
      pullCuspFormalSeries (hodgeOfPkg pkgHT) hg
        (hU_fin_of_orbitChart OC hU_fin_orb c) (hL_ne_of_orbitChart OC hL_ne_orb c)
        (levelCoverTrue U 𝔫).E.O' isIntegrallyClosed_formalRingQ0Lat_of_dvr
        (show (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧)).c ∈
          (⊤ : (levelCoverTrue U 𝔫).Y'.Opens) from trivial)
        (orbitEmbeddedBundle OC B_orb ⟦c⟧).e_cl (ι_orb ⟦c⟧) (hι_orb ⟦c⟧)
        (trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD ⟦c⟧) k
        (topToPreimageTop (hodgeOfPkg pkgHT).U'.ι
          (TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj t) := by
  let c := Quotient.out q; let _ := hU_fin_of_orbitChart OC hU_fin_orb c
  have hDι : (D c).ι = ι_orb ⟦c⟧ :=
    (hD c).trans (ι_cl_out_eq_ι_orb_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb q)
  have htriv : (D c).triv =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (hodgeOfPkg pkgHT).ω) hDι) ≪≫
        trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD ⟦c⟧ := by
    rw [trivOrbOfCusp_abs_mk_out hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD q]
    exact eqToIso_trans_symm_cancel (fun f ↦ (InvertibleSheaf.pullback f).obj (hodgeOfPkg pkgHT).ω)
      hDι (D c).triv
  exact tateQExp_top_eq_pullCuspFormalSeries (hodgeOfPkg pkgHT) hg
    (hU_fin_of_orbitChart OC hU_fin_orb c) (hL_ne_of_orbitChart OC hL_ne_orb c)
    (levelCoverTrue U 𝔫).E.O' isIntegrallyClosed_formalRingQ0Lat_of_dvr
    (orbitEmbeddedBundle OC B_orb ⟦c⟧).e_cl (ι_orb ⟦c⟧) (hι_orb ⟦c⟧)
    (trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD ⟦c⟧)
    (D c) hDι htriv hcodim k t

include hstep hι_orb in
lemma hasConvCuspSection_of_tateQExp_conv_abs (q : Quotient (cuspDiaSetoid p 𝔫))
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ (hodgeOfPkg pkgHT).U'.toScheme))
    (t₁ : ∀ τ, (InvertibleSheaf.pullback (η τ)).obj (hodgeOfPkg pkgHT).ω ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x)
    (k : ℕ)
    (hconv :
      letI := hU_fin_of_orbitChart OC hU_fin_orb (Quotient.out q)
      letI : IsDomain (OC.chart (Quotient.out q)).T := isDomain_formalRingQ0Lat
      letI : IsNoetherianRing (OC.chart (Quotient.out q)).T :=
        isNoetherianRing_formalRingQ0Lat_of_ne_bot hg
          (hL_ne_of_orbitChart OC hL_ne_orb (Quotient.out q)) _
      letI : IsIntegrallyClosed (OC.chart (Quotient.out q)).T :=
        isIntegrallyClosed_formalRingQ0Lat_of_dvr
      ∃ (C_k : ℂ) (s : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)),
        (D (Quotient.out q)).tateQExp hcodim k ⊤ le_top s ≠ 0 ∧
        IsConvergentQSeries (TateCuspData.mapFormalQSeries φO
          ((D (Quotient.out q)).tateQExp hcodim k ⊤ le_top s).1.1)
          (fun τ ↦ C_k * evalViaTriv₁ (η τ) (t₁ τ) k s) ∧
        ∀ g_s : (levelCoverTrue U 𝔫).G,
          IsConvergentQSeries (TateCuspData.mapFormalQSeries φO
            ((D (Quotient.out q)).tateQExp hcodim k ⊤ le_top
              (linSectionsAct ((hodgeOfPkg pkgHT).linω.tensorPow k) g_s s)).1.1)
            (fun τ ↦ C_k * evalViaTriv₁ (η τ) (t₁ τ) k
              (linSectionsAct ((hodgeOfPkg pkgHT).linω.tensorPow k) g_s s))) :
    hasConvCuspSection (hodgeOfPkg pkgHT) hg
      (chartOfYOrbUnr U 𝔫 (OC.orbIdx q) (OC.compQ q) (OC.chartOrb q))
      (orbitEmbeddedBundle OC B_orb q) (hL_ne_orb q) (hU_fin_orb q)
      (ι_orb q) (hι_orb q)
      (trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD q) φO η t₁ k := by
  refine hasConvCuspSection_congr_idx (hodgeOfPkg pkgHT) hg
    (fun q' ↦ chartOfYOrbUnr U 𝔫 (OC.orbIdx q') (OC.compQ q') (OC.chartOrb q'))
    (orbitEmbeddedBundle OC B_orb) hL_ne_orb hU_fin_orb ι_orb hι_orb
    (trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD)
    φO η t₁ k (Quotient.out_eq q) ?_
  obtain ⟨C_k, s, hs_ne, hconv_s, hconv_gs⟩ := hconv
  have hq (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)) :=
    tateQExp_out_eq_pullCuspFormalSeries_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb
      D hD q hcodim k t
  refine ⟨C_k, s, ?_, ?_, fun g_s ↦ ?_⟩
  · dsimp only; exact (hq s) ▸ hs_ne
  · dsimp only; exact (hq s) ▸ hconv_s
  · dsimp only; exact (hq _) ▸ hconv_gs g_s

include hstep hι_orb in
lemma tateTrivOfOrbit_tateQExp_out_eq_abs (hpos : HPosProp F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫))
    (hcodim : ∀ x ∉ formalPuncturedSpec (OC.chart (Quotient.out q)).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'), 2 ≤ Order.coheight x)
    (k : ℕ) (t : Γ((TauCeti.tensorPow (hodgeOfPkg pkgHT).ω k).obj, ⊤)) :
    let H := hodgeOfPkg pkgHT
    let B_true := completedStalkHFracBundle_trueCover_of_orbit OC B_orb
    let ι_cl : ∀ c₀, (formalPuncturedCusp (CuspFormalRing OC c₀ (levelCoverTrue U 𝔫).E.O')
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶ H.U'.toScheme :=
      fun c₀ ↦ letI := hU_fin_of_orbitChart OC hU_fin_orb c₀
        (B_true c₀).puncturedClosedMor hg (hL_ne_of_orbitChart OC hL_ne_orb c₀)
          (levelCoverTrueAbelianOpen U 𝔫) (hbdry c₀)
    let hι_cl := fun c₀ ↦ letI := hU_fin_of_orbitChart OC hU_fin_orb c₀
      (B_true c₀).puncturedClosedMor_comp hg (hL_ne_of_orbitChart OC hL_ne_orb c₀)
        (levelCoverTrueAbelianOpen U 𝔫) (hbdry c₀)
    let triv_cl := transportTrivClFromOrbit OC ι_orb
      (trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD)
      ι_cl (fun c₀ ↦ ι_cl_eq_ι_orb_comp_step OC B_orb c₀ (ι_orb ⟦c₀⟧) (hι_orb ⟦c₀⟧)
        (ι_cl c₀) (hι_cl c₀))
    let TT' := toTrueFormalTateTrivInputOfTrivCl (B_true := B_true)
      (hL_ne_of_orbitChart OC hL_ne_orb) (hU_fin_of_orbitChart OC hU_fin_orb) hbdry triv_cl
    letI : IsDomain (OC.chart (Quotient.out q)).T := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (OC.chart (Quotient.out q)).T := TT'.instNoethT (Quotient.out q)
    letI : IsIntegrallyClosed (OC.chart (Quotient.out q)).T := TT'.instICT (Quotient.out q)
    (TT'.trivHodge (Quotient.out q)).tateQExp (TT'.hcodim (Quotient.out q)) k ⊤ le_top t =
      (D (Quotient.out q)).tateQExp hcodim k ⊤ le_top t := by
  intro H B_true ι_cl hι_cl triv_cl TT'
  let c := Quotient.out q
  let _ : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c).T := TT'.instNoethT c
  let _ : IsIntegrallyClosed (OC.chart c).T := TT'.instICT c
  have h1 : (OC.cuspStepG c)⁻¹ = 1 := by rw [hstep, cuspStepG_out U 𝔫 q, inv_one]
  have hι_eq : ι_cl c = ι_orb ⟦c⟧ :=
    ι_cl_out_eq_ι_orb_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb q
  have hray : cuspStepRay p c = 1 := cuspStepRay_out p q
  have hsign : (puncturedSignUnit (L := (OC.chart c).L) (M := (OC.chart c).M_hi)
      (hL := (OC.chart c).hL) (U := (OC.chart c).U) (hU := (OC.chart c).hU)
      (hUL := (OC.chart c).hUL) (levelCoverTrue U 𝔫).E.O' p 1
      (cuspStepRay p c) (Quotient.out (s := cuspDiaSetoid p 𝔫) ⟦c⟧)).val = 1 := by
    rw [hray]
    change puncturedCuspGlobalRingHom _ _
      (FormalRingQ0Lat.constHom _ (cuspDiaRaySign p 1 1 (Quotient.out ⟦c⟧))) = 1
    rw [cuspDiaRaySign_one 1 hpos, map_one, map_one]
  have hι_D : (TT'.trivHodge c).ι = (D c).ι := (hD c).symm
  have htriv_cl : triv_cl c =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω) hι_eq) ≪≫
        trivOrbOfCusp_abs hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD ⟦c⟧ :=
    transportTriv_one_one H.linω h1 (ι_orb ⟦c⟧) (ι_cl c) _ hι_eq _ hsign
  have htriv : (TT'.trivHodge c).triv =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω) hι_D) ≪≫ (D c).triv := by
    change triv_cl c = _
    rw [htriv_cl, trivOrbOfCusp_abs_mk_out hL_ne_orb hU_fin_orb hbdry hstep ι_orb hι_orb D hD q]
    exact eqToIso_trans_cancel (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω)
      hι_eq ((hD c).trans hι_eq).symm hι_D (D c).triv
  exact tateQExp_congr (TT'.trivHodge c) (D c) hι_D htriv (TT'.hcodim c) hcodim k ⊤ le_top le_top t

end WithFamily

end AbstractOrbTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
