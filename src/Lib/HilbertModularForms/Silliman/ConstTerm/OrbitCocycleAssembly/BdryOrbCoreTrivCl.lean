module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryOrbFactorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryOrbSignAndAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.LocalTrivTensor
import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.TateLocalEval
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality

/-!
# Boundary Renormalization Helpers for Cusp-Orbit Trivializations

Constructs `wTrivOrb_of_trivCl`, `wTriv_of_trivCl`, `hwTriv_of_trivCl`, and local Tate
constant-term evaluation helpers parameterized on `(hbdry_c, triv_cl)` rather than
`OPT : S7OptionCBridgeData`.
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
open Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

lemma unit_cancel_mul_trivCl {R : Type} [CommRing R] (u₁ u₂ : Rˣ) (q : ℕ) (a b : R) :
    ((u₁ * u₂⁻¹ : Rˣ) : R) ^ q * ((u₂ : R) ^ q * (a * b)) = a * ((u₁ : R) ^ q * b) := by
  have hc : (↑u₂⁻¹ : R) ^ q * (u₂ : R) ^ q = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  rw [Units.val_mul, mul_pow]
  calc ((u₁ : R) ^ q * (↑u₂⁻¹ : R) ^ q) * ((u₂ : R) ^ q * (a * b))
      = (u₁ : R) ^ q * ((↑u₂⁻¹ : R) ^ q * (u₂ : R) ^ q) * (a * b) := by ring
    _ = a * ((u₁ : R) ^ q * b) := by rw [hc, mul_one]; ring

lemma iso_eq_eqToIso_trans_trivCl {C : Type*} [Category C] {X Y : C} (h : X = X) (e : X ≅ Y) :
    e = eqToIso h ≪≫ e := by
  rw [eqToIso_refl, Iso.refl_trans]

private lemma pullbackPowUnitIso_eqToIso_triv_app' {Z U' : Scheme.{0}} (ω : InvertibleSheaf U')
    {ι₁ ι₂ : Z ⟶ U'} (h : ι₁ = ι₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z)
    (htriv : triv₂ =
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) h.symm) ≪≫ triv₁)
    {W : U'.Opens} (hpre₁ : (⊤ : Z.Opens) ≤ ι₁ ⁻¹ᵁ W) (hpre₂ : (⊤ : Z.Opens) ≤ ι₂ ⁻¹ᵁ W)
    (k : ℕ) (x : Γ((TauCeti.tensorPow ω k).obj, W)) :
    (pullbackPowUnitIso ι₂ triv₂ k).hom.app ⊤ (ι₂.pullbackSectionsLE _ W ⊤ hpre₂ x) =
    (pullbackPowUnitIso ι₁ triv₁ k).hom.app ⊤ (ι₁.pullbackSectionsLE _ W ⊤ hpre₁ x) := by
  subst h; subst htriv; rw [eqToIso_refl, Iso.refl_trans]

private lemma pullbackPowUnitIso_opens_heq' {X U' : Scheme.{0}} {V₁ V₂ : X.Opens} (hV : V₁ = V₂)
    (ω : InvertibleSheaf U') (ι₁ : V₁.toScheme ⟶ U') (ι₂ : V₂.toScheme ⟶ U') (hι : HEq ι₁ ι₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial V₁.toScheme)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial V₂.toScheme)
    (htriv : HEq triv₁ triv₂)
    {W : U'.Opens} (hpre₁ : (⊤ : V₁.toScheme.Opens) ≤ ι₁ ⁻¹ᵁ W)
    (hpre₂ : (⊤ : V₂.toScheme.Opens) ≤ ι₂ ⁻¹ᵁ W)
    (k : ℕ) (x : Γ((TauCeti.tensorPow ω k).obj, W)) :
    HEq (show Γ(V₁.toScheme, ⊤) from
        (pullbackPowUnitIso ι₁ triv₁ k).hom.app ⊤ (ι₁.pullbackSectionsLE _ W ⊤ hpre₁ x))
      (show Γ(V₂.toScheme, ⊤) from
        (pullbackPowUnitIso ι₂ triv₂ k).hom.app ⊤ (ι₂.pullbackSectionsLE _ W ⊤ hpre₂ x)) := by
  subst hV; subst hι; subst htriv; rfl

lemma tateConstTerm_eq_local_trivCl
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (D_c : FormalCuspChartData (F := F) L.E.O' L.sY')
    (hU_fin : D_c.U.FiniteIndex) (hg : 2 ≤ Module.finrank ℚ F) (hL_ne : D_c.L ≠ ⊥)
    [D_c.U.FiniteIndex] [IsDomain D_c.T] [IsNoetherianRing D_c.T] [IsIntegrallyClosed D_c.T]
    (D : FormalTateHodgeTriv H.ω D_c.T (FormalRingQ0Lat.augIdeal L.E.O'))
    (hcodim : ∀ x ∉ formalPuncturedSpec D_c.T (FormalRingQ0Lat.augIdeal L.E.O'),
      2 ≤ Order.coheight x)
    (e_cl : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk D_c.c))
      (L.Y'.presheaf.stalk D_c.c) ≃+* D_c.T)
    (ι_cl : (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme)
    (hι_cl : ι_cl ≫ H.U'.ι =
      (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).ι ≫
        Spec.map (CommRingCat.ofHom
          (e_cl.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk D_c.c) _))) ≫
        L.Y'.fromSpecStalk D_c.c)
    (hι_eq : D.ι = ι_cl)
    (triv_cl : (InvertibleSheaf.pullback ι_cl).obj H.ω ≅ InvertibleSheaf.trivial _)
    (htriv : triv_cl =
      eqToIso (congrArg (fun f : (formalPuncturedSpec D_c.T
          (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H.U'.toScheme ↦
        (InvertibleSheaf.pullback f).obj H.ω) hι_eq.symm) ≪≫ D.triv)
    (V' : (quotient L.σY').Opens)
    (hcW' : D_c.c ∈ projection L.σY' Q.hσ ⁻¹ᵁ V')
    (hV' : Set.range (D.ι ≫ hodgeOpenProj H).base ⊆ (V' : Set (quotient L.σY')))
    (eV' : (InvertibleSheaf.pullback V'.ι).obj Q.ℒ_even ≅ InvertibleSheaf.trivial V'.toScheme)
    (q : ℕ) (r : Fin H.m) (s : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    FormalRingQ0Lat.constCoeffHom L.E.O'
        (formalPuncturedTopEquiv D_c.T (FormalRingQ0Lat.augIdeal L.E.O') hcodim
          (D.trivSections (2 * (H.m * q + r.1) + 1) ⊤ le_top
            (liftSectionToHodgePowO H hπ_over eℒ q r s))) =
      (Units.map (FormalRingQ0Lat.constCoeffHom L.E.O').toMonoidHom
        (Units.map (formalPuncturedTopEquiv D_c.T (FormalRingQ0Lat.augIdeal L.E.O')
            hcodim).toRingHom.toMonoidHom
          (formalLocalTrivUnit (D.ι ≫ hodgeOpenProj H) V' hV' eV'
            ((InvertibleSheaf.pullbackComp D.ι (hodgeOpenProj H)).symm.app Q.ℒ_even ≪≫
              (InvertibleSheaf.pullback D.ι).mapIso eℒ ≪≫ D.trivPow (2 * H.m)))) : L.E.O') ^ q *
        FormalRingQ0Lat.constCoeffHom L.E.O'
          (pullCuspFormalSeries H hg hU_fin hL_ne L.E.O' inferInstance hcW' e_cl ι_cl hι_cl triv_cl
            (2 * r.1 + 1)
            (pullHodgeSection H r V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s))) := by
  let eq_top := formalPuncturedTopEquiv D_c.T (FormalRingQ0Lat.augIdeal L.E.O') hcodim
  have hpreU_cl : (⊤ : (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme.Opens) ≤
      ι_cl ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V')) := fun z _ ↦ by
    have hz := congrArg (fun f : (formalPuncturedCusp D_c.T _).toScheme ⟶ L.Y' ↦ f z) hι_cl
    have hmem := range_adicCompletion_fromSpecStalk_subset D_c.c (projection L.σY' Q.hσ ⁻¹ᵁ V') hcW'
      D_c.T e_cl (formalPuncturedCusp _ _).ι ⟨z, rfl⟩
    change H.U'.ι (ι_cl z) ∈ (projection L.σY' Q.hσ ⁻¹ᵁ V' : Set L.Y')
    exact hz.symm ▸ hmem
  have hpreU_tt : (⊤ : (formalPuncturedSpec D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme.Opens) ≤
      D.ι ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V')) := fun z _ ↦ hV' ⟨z, rfl⟩
  have h1 := pullbackPowUnitIso_eqToIso_triv_app'
    (Z := (formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O')).toScheme)
    H.ω hι_eq D.triv triv_cl htriv hpreU_tt hpreU_cl (2 * r.1 + 1)
    (pullHodgeSection H r V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s))
  have h2 := pullCuspSection_eq_pullbackSectionsLE H hcW' e_cl ι_cl hι_cl triv_cl
    (2 * r.1 + 1) hpreU_cl
    (pullHodgeSection H r V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s))
  have htate_sec := trivSections_liftSectionToHodgePowO_eq_local H hπ_over eℒ D V' hV' eV' q r s
  have h12 := h1.symm.trans h2.symm
  have hhart := formalPuncturedTopEquiv_eq_hartogs hg hL_ne L.E.O' hcodim
    (pullCuspSection H hcW' e_cl ι_cl hι_cl triv_cl (2 * r.1 + 1)
      (pullHodgeSection H r V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s)))
  have hspec : formalPuncturedSpec D_c.T (FormalRingQ0Lat.augIdeal L.E.O') =
      formalPuncturedCusp D_c.T (FormalRingQ0Lat.augIdeal L.E.O') := rfl
  have hval (hpre₁ : (⊤ : (formalPuncturedSpec D_c.T
        (FormalRingQ0Lat.augIdeal L.E.O')).toScheme.Opens) ≤
      D.ι ⁻¹ᵁ (H.U'.ι ⁻¹ᵁ (projection L.σY' Q.hσ ⁻¹ᵁ V'))) :=
    (congrArg (fun x : Γ((formalPuncturedSpec D_c.T _).toScheme, ⊤) ↦ eq_top x)
      (eq_of_heq ((pullbackPowUnitIso_opens_heq' hspec H.ω D.ι D.ι HEq.rfl D.triv D.triv HEq.rfl
        hpre₁ hpreU_tt (2 * r.1 + 1)
        (pullHodgeSection H r V' (localTrivSection V' Q.ℒ_even (H.ℰ_O r) eV' q s))).trans
        (heq_of_eq h12)))).trans hhart
  have hccE : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S) {x u y : R} {z : S},
      x = u ^ q * y → f y = z → f x = f u ^ q * z := by
    intro _ _ _ _ f _ _ _ _ hx hy; rw [hx, map_mul, map_pow, hy]
  have hccH : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x u y : R},
      x = u ^ q * y → f x = f u ^ q * f y := by
    intro _ _ _ _ f _ _ _ hx; rw [hx, map_mul, map_pow]
  have htop := (hccE eq_top htate_sec rfl).trans (congrArg (_ * ·) (hval _))
  exact hccH (FormalRingQ0Lat.constCoeffHom L.E.O') htop

lemma bdryEvalO_eq_of_eq_trivCl {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D₁ D₂ : S7OLevelBoundaryData P L Q} (hD : D₁ = D₂) (hpos : HPosProp F p 𝔫)
    (htriv₁ : (InvertibleSheaf.pullback D₁.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (htriv₂ : (InvertibleSheaf.pullback D₂.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _) (hht : HEq htriv₁ htriv₂)
    (q : ℕ) (r₁ : Fin D₁.hodge.m) (r₂ : Fin D₂.hodge.m) (hr : HEq r₁ r₂)
    (s₁ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D₁.hodge.ℰ_O r₁, ⊤))
    (s₂ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D₂.hodge.ℰ_O r₂, ⊤)) (hs : HEq s₁ s₂)
    (c : CuspPUnramFin p 𝔫) :
    (bdryEvalO D₁ hpos htriv₁ q r₁ s₁).1 c.1.out =
      (bdryEvalO D₂ hpos htriv₂ q r₂ s₂).1 c.1.out := by
  subst hD; subst hht; subst hr; subst hs; rfl

private lemma trivSections_congr_k' {X : Scheme.{0}} {ω : InvertibleSheaf X}
    {T : Type} [CommRing T] {I : Ideal T} (D : FormalTateHodgeTriv ω T I)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (x₁ : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (x₂ : Γ((TauCeti.tensorPow ω k₂).obj, ⊤))
    (hx : HEq x₁ x₂) :
    D.trivSections k₁ ⊤ le_top x₁ = D.trivSections k₂ ⊤ le_top x₂ := by
  subst hk; subst hx; rfl

section WTrivCl

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
  {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
  {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}

private lemma tateQExpHodgeLinear_apply_trivCl
    (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC) (k : ℕ) (c : CuspPUnramFin p 𝔫)
    (x : Γ((TauCeti.tensorPow TT.hodge.ω k).obj, ⊤)) :
    let _ : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
    let _ : IsNoetherianRing (OC.chart c).T := TT.instNoethT c
    let _ : IsIntegrallyClosed (OC.chart c).T := TT.instICT c
    TT.tateQExpHodgeLinear k c x =
      (TT.trivHodge c).tateQExp (TT.hcodim c) k ⊤ le_top x := rfl

private lemma tateQExpLiftLinear_apply_trivCl
    (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC) (q : ℕ) (r : Fin pkgHT.m)
    (c : CuspPUnramFin p 𝔫)
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)) :
    TT.tateQExpLiftLinear q r c s =
      TT.tateQExpHodgeLinear (2 * (pkgHT.m * q + r.1) + 1) c
        (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s) := by
  let _ : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨pkgHT.Q.toPow.toQuot.sBase⟩
  let _ : TT.hodge.U'.toScheme.Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨TT.hodge.U'.ι ≫ (levelCoverTrue U 𝔫).sY'⟩
  let _ : Module (levelCoverTrue U 𝔫).E.O'
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  let _ : Module (levelCoverTrue U 𝔫).E.O'
    Γ((TauCeti.tensorPow TT.hodge.ω (2 * (pkgHT.m * q + r.1) + 1)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  let _ : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c).T :=
    (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
  let f : Γ((TauCeti.tensorPow TT.hodge.ω (2 * (pkgHT.m * q + r.1) + 1)).obj, ⊤) →ₗ[(levelCoverTrue U 𝔫).E.O']
      (OC.chart c).T := TT.tateQExpHodgeLinear (2 * (pkgHT.m * q + r.1) + 1) c
  let g : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) →ₗ[(levelCoverTrue U 𝔫).E.O']
      Γ((TauCeti.tensorPow TT.hodge.ω (2 * (pkgHT.m * q + r.1) + 1)).obj, ⊤) :=
    liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r
  have h_eq : TT.tateQExpLiftLinear q r c = f.comp g := rfl
  have h_1 : TT.tateQExpLiftLinear q r c s = (f.comp g) s := congrArg (fun φ ↦ φ s) h_eq
  have h_2 : (f.comp g) s = f (g s) := LinearMap.comp_apply f g s
  have h_g : g s = liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s := rfl
  exact h_1.trans (h_2.trans (congrArg f h_g))

lemma tateConstTermLiftLinear_apply_trivCl
    (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC) (q : ℕ) (r : Fin pkgHT.m)
    (c : CuspPUnramFin p 𝔫)
    [IsDomain (OC.chart c).T] [IsNoetherianRing (OC.chart c).T] [IsIntegrallyClosed (OC.chart c).T]
    (s : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)) :
    TT.tateConstTermLiftLinear q r c s =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (formalPuncturedTopEquiv (OC.chart c).T
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (TT.hcodim c)
          ((TT.trivHodge c).trivSections (2 * (TT.hodge.m * q + r.1) + 1) ⊤ le_top
            (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s))) := by
  let _ : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c).T := TT.instNoethT c
  let _ : IsIntegrallyClosed (OC.chart c).T := TT.instICT c
  have h1 : TT.tateConstTermLiftLinear q r c s =
      FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (TT.tateQExpLiftLinear q r c s) := rfl
  have h2 := tateQExpLiftLinear_apply_trivCl TT q r c s
  have h3 := tateQExpHodgeLinear_apply_trivCl TT (2 * (pkgHT.m * q + r.1) + 1) c
    (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s)
  have h4 : (TT.trivHodge c).tateQExp (TT.hcodim c) (2 * (pkgHT.m * q + r.1) + 1) ⊤ le_top
        (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s) =
      formalPuncturedTopEquiv (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (TT.hcodim c)
        ((TT.trivHodge c).trivSections (2 * (pkgHT.m * q + r.1) + 1) ⊤ le_top
          (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s)) := rfl
  have h5 := trivSections_congr_k' (TT.trivHodge c)
    (show 2 * (pkgHT.m * q + r.1) + 1 = 2 * (TT.hodge.m * q + r.1) + 1 from rfl)
    (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s)
    (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r s) HEq.rfl
  exact h1.trans (congrArg (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O')
    (h2.trans (h3.trans (h4.trans (congrArg _ h5)))))

variable [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  (hbdry_c : ∀ c : CuspPUnramFin p 𝔫,
    ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
  (triv_cl : ∀ c : CuspPUnramFin p 𝔫,
    let _ := hU_fin c
    (InvertibleSheaf.pullback
      ((B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
        (hbdry_c c))).obj
      (hodgeOfPkg pkgHT).ω ≅ InvertibleSheaf.trivial _)

theorem trivHodge_ι_eq_puncturedClosedMor_of_trivCl (c : CuspPUnramFin p 𝔫) :
    let _ := hU_fin c
    ((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).ι =
      (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c) :=
  rfl

theorem range_trivHodge_proj_subset_of_trivCl
    (c : CuspPUnramFin p 𝔫) {V' : (quotient (levelCoverTrue U 𝔫).σY').Opens}
    (hc : OC.toMultiCuspTateModel.sec c (closedPoint (levelCoverTrue U 𝔫).E.O') ∈ V') :
    Set.range (((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).ι ≫
        hodgeOpenProj (toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).hodge).base ⊆
      (V' : Set _) := by
  let _ := hU_fin c
  let π := projection (levelCoverTrue U 𝔫).σY' pkgHT.Q.toPow.toQuot.hσ
  have hcW : (OC.chart c).c ∈ π ⁻¹ᵁ V' := by
    change π ((OC.chart c).c) ∈ V'; rw [← (OC.chart c).section_closedPoint]; exact hc
  rintro _ ⟨z, rfl⟩
  have hι : (show (formalPuncturedCusp (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
      (levelCoverTrueAbelianOpen U 𝔫).toScheme from
      ((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).ι) =
      (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c) := rfl
  have hcomp := (B_true c).puncturedClosedMor_comp hg (hL_ne c)
    (levelCoverTrueAbelianOpen U 𝔫) (hbdry_c c)
  let R : Type := (levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c
  let φ_cl : R →+* (OC.chart c).T :=
    (B_true c).e_cl.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have hz : (levelCoverTrueAbelianOpen U 𝔫).ι
      (((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).ι z) =
      ((formalPuncturedCusp (OC.chart c).T _).ι ≫
        Spec.map (CommRingCat.ofHom φ_cl) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c) z :=
    (congrArg (fun f : (formalPuncturedCusp (OC.chart c).T _).toScheme ⟶
        (levelCoverTrueAbelianOpen U 𝔫).toScheme ↦
      (levelCoverTrueAbelianOpen U 𝔫).ι (f z)) hι).trans
      (congrArg (fun f : (formalPuncturedCusp (OC.chart c).T _).toScheme ⟶
        (levelCoverTrue U 𝔫).Y' ↦ f z) hcomp)
  have hmem := range_adicCompletion_fromSpecStalk_subset (OC.chart c).c (π ⁻¹ᵁ V') hcW
    (OC.chart c).T (B_true c).e_cl (formalPuncturedCusp _ _).ι ⟨z, rfl⟩
  change (levelCoverTrueAbelianOpen U 𝔫).ι
    (((toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl).trivHodge c).ι z) ∈
    (π ⁻¹ᵁ V' : Set _)
  exact hz.symm ▸ hmem

/-- Per-orbit renormalization unit comparing `htriv_bdry_any` with `TT.trivℒEven` at
`c₀ := Quotient.out q_orb` for `toTrueFormalTateTrivInputOfTrivCl`. -/
def wTrivOrb_of_trivCl (q_orb : Quotient (cuspDiaSetoid p 𝔫)) :
    (levelCoverTrue U 𝔫).E.O'ˣ :=
  let c₀ : CuspPUnramFin p 𝔫 := Quotient.out q_orb
  let TT := toTrueFormalTateTrivInputOfTrivCl hL_ne hU_fin hbdry_c triv_cl
  let CB := trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData
  let ch := chosenBasicOpenTriv OC c₀
  let V' : (quotient (levelCoverTrue U 𝔫).σY').Opens :=
    (quotient (levelCoverTrue U 𝔫).σY').basicOpen ch.1
  let eV' := ch.2.2.some
  have hsecV' : Set.range (OC.toMultiCuspTateModel.sec c₀).base ⊆
      (V' : Set (quotient (levelCoverTrue U 𝔫).σY')) := fun _ ⟨z, hz⟩ ↦ hz ▸
    ((IsLocalRing.specializes_closedPoint z).map
      (OC.toMultiCuspTateModel.sec c₀).continuous).mem_open V'.isOpen ch.2.1
  let u_bdry : (levelCoverTrue U 𝔫).E.O'ˣ :=
    bdryLocalTrivUnit CB (htriv_bdry_any CB pkgHT.Q.toPow.toQuot.ℒ_even) c₀ V' hsecV' eV'
  let u_form := formalLocalTrivUnit ((TT.trivHodge c₀).ι ≫ hodgeOpenProj TT.hodge) V'
    (range_trivHodge_proj_subset_of_trivCl hbdry_c triv_cl c₀ ch.2.1) eV' (TT.trivℒEven c₀)
  let _ : IsDomain (OC.chart c₀).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c₀).T := TT.instNoethT c₀
  let _ : IsIntegrallyClosed (OC.chart c₀).T := TT.instICT c₀
  let u_T : (OC.chart c₀).Tˣ :=
    Units.map (formalPuncturedTopEquiv (OC.chart c₀).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
      (TT.hcodim c₀)).toRingHom.toMonoidHom u_form
  let u_tate : (levelCoverTrue U 𝔫).E.O'ˣ :=
    Units.map (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O').toMonoidHom u_T
  u_tate * u_bdry⁻¹

/-- `G_dia`-invariant boundary renormalization unit for `S7AnalyticGlueBridgeData.wTriv`. -/
def wTriv_of_trivCl (c : CuspPUnramFin p 𝔫) : (levelCoverTrue U 𝔫).E.O'ˣ :=
  wTrivOrb_of_trivCl hbdry_c triv_cl ⟦c⟧

/-- `G_dia`-invariance (`S7AnalyticGlueBridgeData.hwTriv`) of `wTriv_of_trivCl`. -/
theorem hwTriv_of_trivCl (c₁ c₂ : CuspPUnramFin p 𝔫) (hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    wTriv_of_trivCl hbdry_c triv_cl c₁ = wTriv_of_trivCl hbdry_c triv_cl c₂ :=
  congrArg (wTrivOrb_of_trivCl hbdry_c triv_cl) (Quotient.sound hrel)

end WTrivCl

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
