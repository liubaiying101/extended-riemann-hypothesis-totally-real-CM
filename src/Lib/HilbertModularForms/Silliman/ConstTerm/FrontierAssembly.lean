module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticAndCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComponentSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeometricallyConnected
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.UnramifiedSetup
import Mathlib.Tactic.HaveI

/-!
# Integral Constant-Term Frontier Assembly (`routeCppConstTermLift_ge2_of_frontier`)

Combines base-change, GAGA, cusp-boundary, and geometric connectedness packages
(`geometricallyConnected_rmMinCompactAug_genericFiber`) and isolates the remaining cover,
splitting, and key-formula hypotheses inside `S7RouteCppFrontier`, proving
`routeCppConstTermLift_ge2_of_frontier`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.GAGA
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

/-! ### 1. Componentwise `S2BaseChangePackage` + `CharZeroKeyFormulaPkg` Frontier -/

section ComponentFrontier

/-- Componentwise char-0 Key Formula frontier (for a single polarization ideal `P` and prime `p`):
`GlobalAugmentedSetup`, `LocalCompletionSetup`, and `hgc` (`GeometricallyConnected Y_K`) are all
discharged unconditionally; ONLY `keyFormula` (`rc-s8a`) remains. -/
structure S7ComponentS2S10Frontier {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (p m_aux : ℕ) [Fact p.Prime] [NeZero m_aux] (hpm : ¬ p ∣ m_aux)
    (hg : 2 ≤ Module.finrank ℚ F) : Type 2 where
  keyFormula :
    let C := mkS7ComponentGlobalLocal P p m_aux hpm
    let O := OGlob (Nat.card (RMLevelIndex P C.e (C.r * C.r * 1))) C.M m_aux
    letI : IsDomain O := isDomain_cycAway (C.M * m_aux) _
    letI : IsDedekindDomain O := isDedekindDomain_cycAway (C.M * m_aux) _
    letI : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_cycAway (C.M * m_aux) _
    CharZeroKeyFormulaPkg C.G.X C.G.C_aug C.G.hA3

/-- Unconditional `rc-s2` `S2BaseChangePackage` (discharging `hgc` via M6). -/
def mkS7ComponentS2Pkg {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (p m_aux : ℕ) [Fact p.Prime] [NeZero m_aux] (hpm : ¬ p ∣ m_aux)
    (hg : 2 ≤ Module.finrank ℚ F) :
    let C := mkS7ComponentGlobalLocal P p m_aux hpm
    S2BaseChangePackage P C.he odd_one C.hr C.hr3 C.hpad C.i C.h_deg C.G C.S :=
  let C := mkS7ComponentGlobalLocal P p m_aux hpm
  mkS2BaseChangePackage P C.he odd_one C.hr C.hr3 C.hpad C.i C.h_deg hg C.G C.S
    (geometricallyConnected_rmMinCompactAug_genericFiber P p m_aux hpm)

/-- Extracts the full `rc-s2` `S2BaseChangePackage` from `S7ComponentS2S10Frontier`. -/
def S7ComponentS2S10Frontier.s2Pkg {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {hg : 2 ≤ Module.finrank ℚ F}
    (_CF : S7ComponentS2S10Frontier P p m_aux hpm hg) :
    let C := mkS7ComponentGlobalLocal P p m_aux hpm
    S2BaseChangePackage P C.he odd_one C.hr C.hr3 C.hpad C.i C.h_deg C.G C.S :=
  mkS7ComponentS2Pkg P p m_aux hpm hg

end ComponentFrontier

/-! ### 2. Boundary & Sheaf Data Over `quotient levelCover.σY'` -/

section BoundarySheafData

/-- Boundary scheme `iBdry_O : Spec A_O ⟶ quotient L.σY'`, coherent odd-weight sheaves `ℰ r`,
and equivariant cusp restriction morphisms `φ r` for a level cover `L : S7LevelCoverInput p F 𝔫`. -/
structure S7BoundarySheafData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) : Type 2 where
  A_O : Type
  [instCommRingAO : CommRing A_O]
  [instNoethAO : IsNoetherianRing A_O]
  [instAlgAO : Algebra L.E.O' A_O]
  [instFinAO : Module.Finite L.E.O' A_O]
  iBdry_O : Spec (.of A_O) ⟶ quotient L.σY'
  [instClosedBdryO : IsClosedImmersion iBdry_O]
  hiBdry_O : iBdry_O ≫ (mkS7QuotientProjModel L).sBase =
    Spec.map (CommRingCat.ofHom (algebraMap L.E.O' A_O))
  m : ℕ
  hm : 0 < m
  ℰ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R],
    (∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) →
    Fin m →
    (pullback (mkS7QuotientProjModel L).sBase
      (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))).Modules
  [instQcohℰ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin m),
    (ℰ R hpos r).IsQuasicoherent]
  [instFTℰ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin m),
    (ℰ R hpos r).IsFiniteType]
  ρℰ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin m),
    NarrowRayClassGroup 𝔫 →* CategoryTheory.End (ℰ R hpos r)
  σ_cusp : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (_hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
        0 < Algebra.norm ℚ ((u : 𝓞 F) : F)),
    bdryExtRing L.E.O' A_O (extRing L.E R) →ₐ[extRing L.E R]
      (CuspPUnramFin p 𝔫 → extRing L.E R)
  hσ_cusp_dia : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos)
      (a : bdryExtRing L.E.O' A_O (extRing L.E R))
      (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    σ_cusp R hpos a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      σ_cusp R hpos a ⟨mkAdelicCusp 𝔫 g, hg⟩
  φ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin m),
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) (σ_cusp R hpos)
    ℰ R hpos r ⟶
      cuspSkyscraperSheaf (baseChangeBoundaryImmersion (R' := extRing L.E R) iBdry_O hiBdry_O)
        (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R))
  hφ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin m),
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) (σ_cusp R hpos)
    SheafEquivariant (ρℰ R hpos r)
      (cuspSkyscraperAction
        (baseChangeBoundaryImmersion (R' := extRing L.E R) iBdry_O hiBdry_O)
        (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) (σ_cusp R hpos) (hσ_cusp_dia R hpos)))
      (φ R hpos r)

attribute [instance] S7BoundarySheafData.instCommRingAO S7BoundarySheafData.instNoethAO
  S7BoundarySheafData.instAlgAO S7BoundarySheafData.instFinAO
  S7BoundarySheafData.instClosedBdryO S7BoundarySheafData.instQcohℰ S7BoundarySheafData.instFTℰ

/-- Automatically constructs `S7BaseChangeInput p 𝔫 (extRing L.E R)` from `S7BoundarySheafData`. -/
def S7BoundarySheafData.toBaseChangeInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} (BD : S7BoundarySheafData P L)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    S7BaseChangeInput p 𝔫 (extRing L.E R) :=
  let Q := mkS7QuotientProjModel L
  let R' := extRing L.E R
  letI : Fintype Q.T_Ver := Fintype.ofFinite _
  letI : Module.Finite R' (Q.T_Ver →₀ R') :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite R' R' Q.T_Ver).symm
  letI : IsNoetherianRing (bdryExtRing L.E.O' BD.A_O R') :=
    isNoetherianRing_bdryExtRing L.E.O' BD.A_O R'
  letI : IsClosedImmersion (baseChangeProjImmersion (R' := R') (s_O := Q.sBase) Q.j_Ver) :=
    isClosedImmersion_baseChangeProjImmersion (s_O := Q.sBase) Q.j_Ver Q.hj_Ver_snd
  letI : IsClosedImmersion (baseChangeBoundaryImmersion (R' := R') BD.iBdry_O BD.hiBdry_O) :=
    isClosedImmersion_baseChangeBoundaryImmersion BD.iBdry_O BD.hiBdry_O
  { M := Q.T_Ver →₀ R'
    Y := pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))
    j := projSymImmersionExplicit R' Q.T_Ver
      (baseChangeProjImmersion (R' := R') (s_O := Q.sBase) Q.j_Ver)
    eR' := ((pullback.snd Q.sBase _).appTop.hom).comp (Scheme.ΓSpecIso (.of R')).inv.hom
    ℒ := (InvertibleSheaf.pullback (pullback.fst Q.sBase _)).obj Q.ℒ_even
    d := Q.d
    hd := Q.hd
    hℒ := pullback_baseChange_twistingSheaf_iso (s_O := Q.sBase) Q.j_Ver Q.ℒ_even Q.d Q.hℒ_even_iso
    m := BD.m
    hm := BD.hm
    A_bdry := bdryExtRing L.E.O' BD.A_O R'
    iBdry := baseChangeBoundaryImmersion (R' := R') BD.iBdry_O BD.hiBdry_O
    htrivBdry := nonempty_pullback_baseChangeBoundary_iso_trivial Q.ℒ_even BD.iBdry_O BD.hiBdry_O
    h_eR'_iBdry := fun c ↦ by
      have hcomp := baseChangeBoundaryImmersion_comp_snd (R' := R') BD.iBdry_O BD.hiBdry_O
      change (baseChangeBoundaryImmersion (R' := R') BD.iBdry_O BD.hiBdry_O).appTop
        ((pullback.snd Q.sBase _).appTop ((Scheme.ΓSpecIso (.of R')).inv c)) = _
      have h1 : (baseChangeBoundaryImmersion (R' := R') BD.iBdry_O BD.hiBdry_O ≫
          pullback.snd Q.sBase _).appTop ((Scheme.ΓSpecIso (.of R')).inv c) =
          (baseChangeBoundaryImmersion (R' := R') BD.iBdry_O BD.hiBdry_O).appTop
            ((pullback.snd Q.sBase _).appTop ((Scheme.ΓSpecIso (.of R')).inv c)) := by
        rw [Scheme.Hom.comp_appTop]; rfl
      rw [← h1, hcomp]
      exact ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R' (bdryExtRing L.E.O' BD.A_O R')))).symm c
    σ_cusp := BD.σ_cusp R hpos
    hσ_cusp_dia := BD.hσ_cusp_dia R hpos
    ℰ := BD.ℰ R hpos
    ρℰ := BD.ρℰ R hpos
    M_bdry := fun i ↦ C_pkSpace p (2 * i.1 + 1 : ℤ) 𝔫 R'
    instModA_MB := fun i ↦ cuspBdryModule (2 * i.1 + 1 : ℤ) (BD.σ_cusp R hpos)
    instTowerMB := fun i ↦ cuspBdryModule_isScalarTower (2 * i.1 + 1 : ℤ) (BD.σ_cusp R hpos)
    instFinMB := fun i ↦ cuspBdryModule_finite P (2 * i.1 + 1 : ℤ) (BD.σ_cusp R hpos)
    ρM_bdry := fun i ↦
      cuspBdryDiamondAction (2 * i.1 + 1 : ℤ) (BD.σ_cusp R hpos) (BD.hσ_cusp_dia R hpos)
    eM_bdry := fun _ ↦ LinearEquiv.refl R' _
    heM_bdry := fun i ↦
      cuspBdryDiamondAction_rayClassMk (2 * i.1 + 1 : ℤ) (BD.σ_cusp R hpos) (BD.hσ_cusp_dia R hpos)
    heM_bdry_A := fun _ _ _ ↦ rfl
    φ := BD.φ R hpos
    hφ := BD.hφ R hpos }

end BoundarySheafData

/-! ### 3. Minimal Constant-Term Frontier Package `S7RouteCppFrontier` -/

section RouteCppFrontier

/-- **Minimal Route C++ Frontier for Track `S7` (`g ≥ 2`):**
all projective quotient descent, base change, boundary trivialization, `C_pkSpace` module
construction, unit rescaling, complex separation, `formsOverChar` membership, and `constTermMap`
matching are discharged automatically. -/
structure S7RouteCppFrontier (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) : Type 2 where
  hLat : IntegralLatticeFullProp
  m_aux : ℕ
  [instNeZeroMAux : NeZero m_aux]
  hpm_aux : ¬ p ∣ m_aux
  compFrontier : ∀ c : NarrowClassGroup F, S7ComponentS2S10Frontier (P.t c) p m_aux hpm_aux hg
  levelCover : S7LevelCoverInput p F 𝔫
  bdryData : S7BoundarySheafData P levelCover
  uNorm : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
      (_hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
        0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) (_r : Fin bdryData.m),
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → (extRing levelCover.E R)ˣ
  huNorm_K1 : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin bdryData.m) g w,
    w ∈ K1 𝔫 → uNorm R hpos r (g * w) = uNorm R hpos r g
  huNorm_borel : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin bdryData.m) g b,
    b ∈ BorelPlus F → uNorm R hpos r (diagEmb b * g) = uNorm R hpos r g
  huNorm_dia : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin bdryData.m)
      (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) g,
    uNorm R hpos r (g * scalarGL (primeToIdele 𝔫 𝔞)) = uNorm R hpos r g
  qExpSec : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (q : ℕ) (r : Fin bdryData.m),
    let B := bdryData.toBaseChangeInput R hpos
    Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) → QExpansion F (extRing levelCover.E R)
  gagaSpec : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos)
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) (q : ℕ) (r : Fin bdryData.m),
    let R' := extRing levelCover.E R
    let B := bdryData.toBaseChangeInput R hpos
    let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
      ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
    let ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ :=
      (Units.map (algebraMap R R').toMonoidHom).comp ψ
    ∀ (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
      2 ≤ 2 * (bdryData.m * q + r.1) + 1 →
      (∀ g : NarrowRayClassGroup 𝔫,
        sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
          B.eR' (ψ' g : R') • s) →
      ∀ (φ' : R' →+* ℂ),
        ∃ (Alg : Type) (_ : AddCommGroup Alg) (_ : Module ℂ Alg)
          (I : RouteCppComponentGAGAInput P p (2 * (bdryData.m * q + r.1) + 1 : ℤ) 𝔫 Alg)
          (sℂ : Alg),
          (∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
            I.algDiamond 𝔞 sℂ =
              (((Units.map φ'.toMonoidHom).comp ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂˣ) : ℂ) •
                sℂ) ∧
          I.algQExp sℂ = QExpansion.map φ' (qExpSec R hpos q r s) ∧
          I.algConstMap sℂ =
            φ' ∘ ((cuspBdryEquiv B r
              (fun q' ↦ cuspUnitMulEquiv (fun g ↦ uNorm R hpos r g ^ q')
                (fun g w hw ↦ by rw [huNorm_K1 R hpos r g w hw])
                (fun g b hb ↦ by rw [huNorm_borel R hpos r g b hb]))
              (fun q' ↦ cuspUnitMulEquiv_diamond (fun g ↦ uNorm R hpos r g ^ q')
                (fun g w hw ↦ by rw [huNorm_K1 R hpos r g w hw])
                (fun g b hb ↦ by rw [huNorm_borel R hpos r g b hb])
                (fun 𝔞 g ↦ by rw [huNorm_dia R hpos r 𝔞 g]))
              (fun q' a ↦ cuspUnitMulEquiv_pointwise (fun g ↦ uNorm R hpos r g ^ q')
                (fun g w hw ↦ by rw [huNorm_K1 R hpos r g w hw])
                (fun g b hb ↦ by rw [huNorm_borel R hpos r g b hb])
                (B.σ_cusp a))
              q).symm
              (((sectionsFunctor ⊤).map
                ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)).1
  cuspSplit : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos) (r : Fin bdryData.m),
    let B := bdryData.toBaseChangeInput R hpos
    ∀ y : B.Y, y ∈ Set.range B.iBdry.base → B.CuspSplit r y

attribute [instance] S7RouteCppFrontier.instNeZeroMAux

/-- Assembles `S7GeomInput p F P 𝔫` automatically from `S7RouteCppFrontier`. -/
def s7GeomInput_of_frontier {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F} (Fr : S7RouteCppFrontier p F P 𝔫 hg) :
    S7GeomInput p F P 𝔫 where
  levelCover := Fr.levelCover
  baseChange := fun R _ _ _ _ _ _ hpos ↦ Fr.bdryData.toBaseChangeInput R hpos
  cuspSplit := fun R _ _ _ _ _ _ hpos r y hy ↦ Fr.cuspSplit R hpos r y hy
  analyticBridge := fun R _ _ _ _ _ _ hpos ψ₀ ↦
    { uScale := fun r q ↦
        cuspUnitMulEquiv (fun g ↦ Fr.uNorm R hpos r g ^ q)
          (fun g w hw ↦ by rw [Fr.huNorm_K1 R hpos r g w hw])
          (fun g b hb ↦ by rw [Fr.huNorm_borel R hpos r g b hb])
      huScale_eq := fun r q ↦
        cuspUnitMulEquiv_diamond (fun g ↦ Fr.uNorm R hpos r g ^ q)
          (fun g w hw ↦ by rw [Fr.huNorm_K1 R hpos r g w hw])
          (fun g b hb ↦ by rw [Fr.huNorm_borel R hpos r g b hb])
          (fun 𝔞 g ↦ by rw [Fr.huNorm_dia R hpos r 𝔞 g])
      huScale_A := fun r q a ↦
        cuspUnitMulEquiv_pointwise (fun g ↦ Fr.uNorm R hpos r g ^ q)
          (fun g w hw ↦ by rw [Fr.huNorm_K1 R hpos r g w hw])
          (fun g b hb ↦ by rw [Fr.huNorm_borel R hpos r g b hb])
          ((Fr.bdryData.toBaseChangeInput R hpos).σ_cusp a)
      qExpSec := fun q r s ↦ Fr.qExpSec R hpos q r s
      hqExpSec_mem := fun q r s hk2 ha_eig ↦ by
        refine mem_formsOverChar_extRing_of_componentGAGA hg Fr.levelCover.E P
          (by exact_mod_cast hk2) 𝔫 Fr.hLat R _ (Fr.qExpSec R hpos q r s) fun φ' ↦ ?_
        obtain ⟨Alg, _, _, I, sℂ, hdia, hq, _⟩ :=
          Fr.gagaSpec R hpos ψ₀ q r s hk2 ha_eig φ'
        exact ⟨Alg, inferInstance, inferInstance, I, sℂ, hdia, hq⟩
      hconstSec := fun q r s hk2 ha_eig φ' f hf hq ↦ by
        obtain ⟨Alg, _, _, I, sℂ, _, hqI, hconstI⟩ :=
          Fr.gagaSpec R hpos ψ₀ q r s hk2 ha_eig φ'
        let G := routeCppGAGAPkg_of_componentInput hg I
        have h1 := constTermMap_eq_of_gaga P G hf (hq.trans hqI.symm)
        exact h1.trans hconstI }

/-- **M5 Main Theorem (`routeCppConstTermLift_ge2_of_frontier`):**
proves the full `g ≥ 2` odd-weight constant-term lifting seam (`RouteCppConstTermLiftProp` for
`2 ≤ Module.finrank ℚ F`) directly from `S7RouteCppFrontier`. -/
theorem routeCppConstTermLift_ge2_of_frontier
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (Fr : S7RouteCppFrontier p F P 𝔫 hg)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R), v ∈ C_pkChar p k 𝔫 R ψ →
        ∃ G_k ∈ formsOverChar P k 𝔫 R ψ,
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v :=
  routeCppConstTermLift_of_s7GeomInput P 𝔫 (s7GeomInput_of_frontier Fr) R ψ₀

end RouteCppFrontier

end Lib.HilbertModularForms.Silliman.ConstTerm
