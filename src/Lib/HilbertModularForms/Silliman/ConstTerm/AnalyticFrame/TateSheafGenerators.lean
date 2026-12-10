module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalPuncturedBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.NormalizedBdryTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.OrbitHodgeTheta
import Mathlib.Tactic.HaveI

/-!
# Induced Tate Generators for `Q.ℒ_even`, `ℰ_O r`, and `liftSectionToHodgePowO`

Given `pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin`, `OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q`,
and `TateTriv : TrueFormalTateTrivInput U 𝔫 pkgHT OC` (matching `TateScheme/Interface.lean`
at every `p`-unramified cusp `c`):
1. `TrueFormalTateTrivInput`: minimal formal punctured-spectrum trivialization of `H.ω` at every
   `p`-unramified cusp `c` (`FormalTateHodgeTriv H.ω T_c I_c`), with Hartogs data and `O'`-base
   compatibility (`hι_over`).
2. `trivℒEven`: derived formal Tate trivialization of `(ι_c ≫ hodgeOpenProj H)^* Q.ℒ_even` from
   `pkgHT.eℒ` and `(trivHodge c).trivPow (2 * m)`.
3. `tateQExpLiftLinear`: `O'`-linear formal Tate `q`-expansion map
   `Γ(Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r, ⊤) →ₗ[O'] (OC.chart c).T` for every `q : ℕ`, `r : Fin m`, and
   `c : CuspPUnramFin p 𝔫` via `liftSectionToHodgePowO` + `(trivHodge c).tateQExp`.
4. `tateConstTermLiftLinear` and `tateBOnlyConstTermLift`: constant-term extraction in `O'` and
   its `cuspB`-only (`N(J)^{-(2mq + 2r + 1)}`) normalized form (`tateBOnlyU₀^q * tateBOnlyBaseU₀`,
   valid for all `p` including `p = 2`).
5. `tateBOnlyConstTermLift_unit_dia`: `G_dia` / Borel-sign transformation law under `hpos`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

section TateSheafGen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}

/-- Minimal formal punctured-spectrum Tate trivialisation package for the Hodge line `H.ω` at all
`p`-unramified cusps `c : CuspPUnramFin p 𝔫`, matching `TateScheme.TateFormalHodgeTriv` verbatim. -/
structure TrueFormalTateTrivInput (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q) : Type 2 where
  trivHodge : ∀ c : CuspPUnramFin p 𝔫,
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm
    FormalTateHodgeTriv H.ω (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
  [instNoethT : ∀ c : CuspPUnramFin p 𝔫, IsNoetherianRing (OC.chart c).T]
  [instICT : ∀ c : CuspPUnramFin p 𝔫, IsIntegrallyClosed (OC.chart c).T]
  hcodim : ∀ c : CuspPUnramFin p 𝔫,
    ∀ x ∉ formalPuncturedSpec (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O'),
      2 ≤ Order.coheight x
  hι_over : ∀ c : CuspPUnramFin p 𝔫,
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob
      pkgHT.m pkgHT.hm
    (trivHodge c).ι ≫ H.U'.ι ≫ (levelCoverTrue U 𝔫).sY' =
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'))

namespace TrueFormalTateTrivInput

variable {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  (TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC)

/-- Shorthand for the Hodge sheaf package on `levelCoverTrue U 𝔫`. -/
abbrev hodge (_TT : TrueFormalTateTrivInput U 𝔫 pkgHT OC) :
    S7HodgeSheafOData (levelCoverTrue U 𝔫) pkgHT.Q.toPow.toQuot :=
  mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm

/-- Derived formal Tate trivialization of `(ι_c ≫ hodgeOpenProj H)^* Q.ℒ_even` obtained by
combining `pkgHT.eℒ : (hodgeOpenProj H)^* Q.ℒ_even ≅ H.ω^{⊗ 2m}` with `(TT.trivHodge c).trivPow`. -/
def trivℒEven (c : CuspPUnramFin p 𝔫) :
    (InvertibleSheaf.pullback ((TT.trivHodge c).ι ≫ hodgeOpenProj TT.hodge)).obj
        pkgHT.Q.toPow.toQuot.ℒ_even ≅
      InvertibleSheaf.trivial _ :=
  (InvertibleSheaf.pullbackComp (TT.trivHodge c).ι (hodgeOpenProj TT.hodge)).symm.app _ ≪≫
    (InvertibleSheaf.pullback (TT.trivHodge c).ι).mapIso pkgHT.eℒ ≪≫
    (TT.trivHodge c).trivPow (2 * pkgHT.m)

/-- Derived formal Tate `q`-expansion of a global section `s ∈ Γ(H.ω^{⊗ k}, ⊤)` at cusp `c`, as an
`O'`-linear map into `(OC.chart c).T` (with `O'` acting via `FormalRingQ0Lat.constHom`). -/
def tateQExpHodgeLinear (k : ℕ) (c : CuspPUnramFin p 𝔫) :
    letI : TT.hodge.U'.toScheme.Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
      ⟨TT.hodge.U'.ι ≫ (levelCoverTrue U 𝔫).sY'⟩
    letI : Module (levelCoverTrue U 𝔫).E.O' Γ((TauCeti.tensorPow TT.hodge.ω k).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
    letI : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c).T :=
      (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
    Γ((TauCeti.tensorPow TT.hodge.ω k).obj, ⊤) →ₗ[(levelCoverTrue U 𝔫).E.O'] (OC.chart c).T :=
  letI : IsDomain (OC.chart c).T := isDomain_formalRingQ0Lat
  letI : IsNoetherianRing (OC.chart c).T := TT.instNoethT c
  letI : IsIntegrallyClosed (OC.chart c).T := TT.instICT c
  letI : TT.hodge.U'.toScheme.Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨TT.hodge.U'.ι ≫ (levelCoverTrue U 𝔫).sY'⟩
  letI : Module (levelCoverTrue U 𝔫).E.O' Γ((TauCeti.tensorPow TT.hodge.ω k).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  letI : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c).T :=
    (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
  { toFun := fun s ↦ (TT.trivHodge c).tateQExp (TT.hcodim c) k ⊤ le_top s
    map_add' := fun s₁ s₂ ↦ map_add _ s₁ s₂
    map_smul' := fun a s ↦ by
      have hsm : ((TT.trivHodge c).tateQExp (TT.hcodim c) k ⊤ le_top) (a • s) =
          (TT.trivHodge c).pullbackFunT (TT.hcodim c) ⊤ le_top
            (((TT.hodge.U'.toScheme.baseRingToStructurePresheaf (levelCoverTrue U 𝔫).E.O').app
              (op ⊤)).hom a) *
          ((TT.trivHodge c).tateQExp (TT.hcodim c) k ⊤ le_top s) :=
        (TT.trivHodge c).tateQExp_smul (TT.hcodim c) k ⊤ le_top _ s
      have hpull : (TT.trivHodge c).pullbackFunT (TT.hcodim c) ⊤ le_top
            (((TT.hodge.U'.toScheme.baseRingToStructurePresheaf (levelCoverTrue U 𝔫).E.O').app
              (op ⊤)).hom a) =
          FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O' a := by
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        change formalPuncturedTopEquiv (OC.chart c).T
            (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (TT.hcodim c)
            ((TT.trivHodge c).ι.appTop.hom
              (Scheme.Modules.baseRingToGlobalSections (levelCoverTrue U 𝔫).E.O'
                TT.hodge.U'.toScheme a)) = _
        rw [Scheme.Modules.baseRingToGlobalSections_apply]
        have hcomp := congrArg (fun f : (formalPuncturedSpec (OC.chart c).T
            (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
              Spec (.of (levelCoverTrue U 𝔫).E.O') ↦
            f.appTop ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv a)) (TT.hι_over c)
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hcomp
        change formalPuncturedTopEquiv _ _ (TT.hcodim c)
            (((TT.hodge.U'.ι ≫ (levelCoverTrue U 𝔫).sY').appTop ≫ (TT.trivHodge c).ι.appTop)
              ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv a)) = _
        rw [show ((TT.hodge.U'.ι ≫ (levelCoverTrue U 𝔫).sY').appTop ≫ (TT.trivHodge c).ι.appTop)
            ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv a) =
            ((Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'))).appTop ≫
              (formalPuncturedSpec (OC.chart c).T _).ι.appTop)
              ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv a) from hcomp]
        let fConst : (levelCoverTrue U 𝔫).E.O' →+* (OC.chart c).T :=
          FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
        have hnat := ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom fConst)).symm a
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
        change formalPuncturedTopEquiv _ _ (TT.hcodim c)
            ((formalPuncturedSpec (OC.chart c).T _).ι.appTop.hom
              ((Spec.map (CommRingCat.ofHom fConst)).appTop.hom
                ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv a))) = _
        rw [hnat]
        exact formalPuncturedTopEquiv_pullback_const (OC.chart c).T
          (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') (TT.hcodim c) _
      rw [hsm, hpull]; rfl }

/-- **`T2` Main `O'`-Linear Tate `q`-Expansion on `Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r`:**
composes `liftSectionToHodgePowO` (using `pkgHT.eℒ` and `pkgHT.Q.hπ_over`) with
`TT.tateQExpHodgeLinear (2 * (pkgHT.m * q + r.1) + 1) c`. -/
def tateQExpLiftLinear (q : ℕ) (r : Fin pkgHT.m) (c : CuspPUnramFin p 𝔫) :
    letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
      ⟨pkgHT.Q.toPow.toQuot.sBase⟩
    letI : Module (levelCoverTrue U 𝔫).E.O'
      Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
    letI : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c).T :=
      (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)
      →ₗ[(levelCoverTrue U 𝔫).E.O'] (OC.chart c).T :=
  letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨pkgHT.Q.toPow.toQuot.sBase⟩
  letI : TT.hodge.U'.toScheme.Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨TT.hodge.U'.ι ≫ (levelCoverTrue U 𝔫).sY'⟩
  letI : Module (levelCoverTrue U 𝔫).E.O'
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  letI : Module (levelCoverTrue U 𝔫).E.O'
    Γ((TauCeti.tensorPow TT.hodge.ω (2 * (pkgHT.m * q + r.1) + 1)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  letI : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c).T :=
    (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
  (TT.tateQExpHodgeLinear (2 * (pkgHT.m * q + r.1) + 1) c).comp
    (liftSectionToHodgePowO TT.hodge pkgHT.Q.hπ_over pkgHT.eℒ q r)

/-- Constant-term extraction `constCoeffHom ∘ tateQExpLiftLinear` in `(levelCoverTrue U 𝔫).E.O'`. -/
def tateConstTermLiftLinear (q : ℕ) (r : Fin pkgHT.m) (c : CuspPUnramFin p 𝔫) :
    letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
      ⟨pkgHT.Q.toPow.toQuot.sBase⟩
    letI : Module (levelCoverTrue U 𝔫).E.O'
      Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)
      →ₗ[(levelCoverTrue U 𝔫).E.O'] (levelCoverTrue U 𝔫).E.O' :=
  letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
    ⟨pkgHT.Q.toPow.toQuot.sBase⟩
  letI : Module (levelCoverTrue U 𝔫).E.O'
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  letI : Module (levelCoverTrue U 𝔫).E.O' (OC.chart c).T :=
    (FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O').toAlgebra.toModule
  let fCC : (OC.chart c).T →+* (levelCoverTrue U 𝔫).E.O' :=
    FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
  let fConst : (levelCoverTrue U 𝔫).E.O' →+* (OC.chart c).T :=
    FormalRingQ0Lat.constHom (levelCoverTrue U 𝔫).E.O'
  let ε : (OC.chart c).T →ₗ[(levelCoverTrue U 𝔫).E.O'] (levelCoverTrue U 𝔫).E.O' :=
    { toFun := fCC
      map_add' := fun x y ↦ map_add fCC x y
      map_smul' := fun a x ↦ by
        change fCC (fConst a * x) = a * fCC x
        rw [map_mul]
        have hcc : fCC (fConst a) = a := by
          change (if PosSupport.zero (OC.chart c).M_hi = PosSupport.zero (OC.chart c).M_hi
            then a else 0) = a
          simp
        rw [hcc] }
  ε.comp (TT.tateQExpLiftLinear q r c)

/-- **`cuspB`-Only Normalized Constant Term (`N(J)^{-(2mq + 2r + 1)}`):** multiplies
`tateConstTermLiftLinear` by `tateBOnlyU₀ OC.pkg pkgHT.m O' c ^ q * tateBOnlyBaseU₀ OC.pkg (2*r+1) O' c`
(valid for all `p` including `p = 2`, zero `√N(I)`). -/
def tateBOnlyConstTermLift (q : ℕ) (r : Fin pkgHT.m) (c : CuspPUnramFin p 𝔫)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ TT.hodge.ℰ_O r, ⊤)) :
    (levelCoverTrue U 𝔫).E.O' :=
  ((tateBOnlyU₀ OC.pkg pkgHT.m (levelCoverTrue U 𝔫).E.O' c : (levelCoverTrue U 𝔫).E.O') ^ q) *
    ((tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' c : (levelCoverTrue U 𝔫).E.O') *
      TT.tateConstTermLiftLinear q r c s₀)

/-- `cuspB`-only unit factor invariance along `cuspDiaAct`. -/
theorem tateBOnlyConstTermLift_unit_dia (q : ℕ) (r : Fin pkgHT.m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    ((tateBOnlyU₀ OC.pkg pkgHT.m (levelCoverTrue U 𝔫).E.O' (cuspDiaAct p 𝔞 c) :
        (levelCoverTrue U 𝔫).E.O') ^ q) *
      (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (cuspDiaAct p 𝔞 c) :
        (levelCoverTrue U 𝔫).E.O') =
    ((tateBOnlyU₀ OC.pkg pkgHT.m (levelCoverTrue U 𝔫).E.O' c : (levelCoverTrue U 𝔫).E.O') ^ q) *
      (tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' c :
        (levelCoverTrue U 𝔫).E.O') := by
  have hrel : (cuspDiaSetoid p 𝔫).r (cuspDiaAct p 𝔞 c) c :=
    Quotient.exact (cuspDiaAct_mk p 𝔞 c)
  have h1 : tateBOnlyU₀ OC.pkg pkgHT.m (levelCoverTrue U 𝔫).E.O' (cuspDiaAct p 𝔞 c) =
      tateBOnlyU₀ OC.pkg pkgHT.m (levelCoverTrue U 𝔫).E.O' c :=
    trueCuspBdryUnit_diaSetoid OC.pkg pkgHT.m (levelCoverTrue U 𝔫).E.O' hrel
  have h2 : tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' (cuspDiaAct p 𝔞 c) =
      tateBOnlyBaseU₀ OC.pkg (2 * r.1 + 1) (levelCoverTrue U 𝔫).E.O' c := by
    change tateBOnlyWeightU₀Quot OC.pkg (2 * r.1 + 1) _ ⟦cuspDiaAct p 𝔞 c⟧ =
      tateBOnlyWeightU₀Quot OC.pkg (2 * r.1 + 1) _ ⟦c⟧
    rw [Quotient.sound hrel]
  rw [h1, h2]

end TrueFormalTateTrivInput

end TateSheafGen

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
