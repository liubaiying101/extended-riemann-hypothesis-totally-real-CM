module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticAndCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.QuotientProjPower
import Mathlib.Tactic.HaveI

/-!
# Unified Common-Base Constant-Term Lifting Interface

Unifies the common global/unramified base `U : S7CommonUnramifiedSetup P p m_aux hpm` with
arbitrary key-formula exponents `M_key := ∏ c, (keyFormula c).expM`:
1. `S7CommonKeyFormulaPkg M`: bundles `CharZeroKeyFormulaPkg (M.X c) (M.C_aug c) (M.hA3 c)` across
   all narrow classes `c : NarrowClassGroup F` over one common `M.OGlob`, with common positive
   exponent `commonExp`.
2. `S7QuotientBoundarySheafData P L Q`: boundary subscheme, coherent sheaves `ℰ`, and equivariant
   cusp maps `φ` parameterized by any `Q : S7QuotientProjModel L` (in particular
   `(mkS7QuotientProjPowModel L M_key hM_key).toQuot`), automatically producing `S7BaseChangeInput`.
3. `S7CommonRouteCppFrontier` and `routeCppConstTermLift_ge2_of_commonFrontier`: proves the
   `g ≥ 2` odd-weight constant-term lifting statement directly from the unified interface.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.GAGA
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

/-! ### 1. Unified Common-`O_glob` Char-0 Key Formula Package -/

section CommonKeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Char-0 Key Formula package across ALL narrow ideal classes `c : NarrowClassGroup F` over ONE
common global cyclotomic Dedekind ring `M.OGlob` (owned by Track `S8a`). -/
structure S7CommonKeyFormulaPkg {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm) : Type 1 where
  keyFormula : ∀ c : NarrowClassGroup F,
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    CharZeroKeyFormulaPkg (M.X c) (M.C_aug c) (M.hA3 c)

/-- Common positive Key-Formula exponent `M_key := ∏ c, (keyFormula c).expM` across all components. -/
def S7CommonKeyFormulaPkg.commonExp {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} {M : S7CommonGlobalModels P p m_aux hpm}
    (K : S7CommonKeyFormulaPkg M) : ℕ :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  ∏ c : NarrowClassGroup F, (K.keyFormula c).expM

theorem S7CommonKeyFormulaPkg.commonExp_pos {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} {M : S7CommonGlobalModels P p m_aux hpm}
    (K : S7CommonKeyFormulaPkg M) : 0 < K.commonExp := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  exact Finset.prod_pos fun c _ ↦ (K.keyFormula c).hexpM

theorem S7CommonKeyFormulaPkg.expM_dvd_commonExp {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux} {M : S7CommonGlobalModels P p m_aux hpm}
    (K : S7CommonKeyFormulaPkg M) (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    (K.keyFormula c).expM ∣ K.commonExp := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  exact Finset.dvd_prod_of_mem (fun c' : NarrowClassGroup F ↦ (K.keyFormula c').expM)
    (Finset.mem_univ c)

end CommonKeyFormula

/-! ### 2. Boundary & Sheaf Data Parameterized by Arbitrary `Q : S7QuotientProjModel L` -/

section QuotientBoundarySheafData

/-- Boundary scheme `iBdry_O : Spec A_O ⟶ quotient L.σY'`, coherent odd-weight sheaves `ℰ r`,
and equivariant cusp restriction morphisms `φ r` for ANY quotient projective model
`Q : S7QuotientProjModel L` (supporting arbitrary Key-Formula exponent `M_key > 0`). -/
structure S7QuotientBoundarySheafData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L) : Type 2 where
  A_O : Type
  [instCommRingAO : CommRing A_O]
  [instNoethAO : IsNoetherianRing A_O]
  [instAlgAO : Algebra L.E.O' A_O]
  [instFinAO : Module.Finite L.E.O' A_O]
  iBdry_O : Spec (.of A_O) ⟶ quotient L.σY'
  [instClosedBdryO : IsClosedImmersion iBdry_O]
  hiBdry_O : iBdry_O ≫ Q.sBase = Spec.map (CommRingCat.ofHom (algebraMap L.E.O' A_O))
  m : ℕ
  hm : 0 < m
  ℰ : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R],
    (∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) →
    Fin m →
    (pullback Q.sBase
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

attribute [instance] S7QuotientBoundarySheafData.instCommRingAO
  S7QuotientBoundarySheafData.instNoethAO S7QuotientBoundarySheafData.instAlgAO
  S7QuotientBoundarySheafData.instFinAO S7QuotientBoundarySheafData.instClosedBdryO
  S7QuotientBoundarySheafData.instQcohℰ S7QuotientBoundarySheafData.instFTℰ

/-- Automatically builds `S7BaseChangeInput p 𝔫 (extRing L.E R)` from
`S7QuotientBoundarySheafData P L Q`. -/
def S7QuotientBoundarySheafData.toBaseChangeInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (BD : S7QuotientBoundarySheafData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    S7BaseChangeInput p 𝔫 (extRing L.E R) :=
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
        (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (algebraMap R' (bdryExtRing L.E.O' BD.A_O R')))).symm c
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

end QuotientBoundarySheafData

/-! ### 3. Unified Common-Base Interface and Assembly -/

section CommonFrontier

/-- Unified Route C++ frontier for Track `S7` (`g ≥ 2`) over ONE common global/unramified base
`U : S7CommonUnramifiedSetup` and arbitrary Key-Formula exponent `M_key = keyPkg.commonExp`. -/
structure S7CommonRouteCppFrontier (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hg : 2 ≤ Module.finrank ℚ F) : Type 2 where
  hLat : IntegralLatticeFullProp
  m_aux : ℕ
  [instNeZeroMAux : NeZero m_aux]
  hpm_aux : ¬ p ∣ m_aux
  setup : S7CommonUnramifiedSetup P p m_aux hpm_aux
  keyPkg : S7CommonKeyFormulaPkg setup.G
  levelCover : S7LevelCoverInput p F 𝔫
  bdryData :
    S7QuotientBoundarySheafData P levelCover
      (mkS7QuotientProjPowModel levelCover keyPkg.commonExp_pos).toQuot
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

attribute [instance] S7CommonRouteCppFrontier.instNeZeroMAux

/-- Assembles `S7GeomInput p F P 𝔫` automatically from `S7CommonRouteCppFrontier`. -/
def s7GeomInput_of_commonFrontier {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F} (Fr : S7CommonRouteCppFrontier p F P 𝔫 hg) :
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

/-- **Unified `g ≥ 2` odd-weight constant-term lifting theorem from `S7CommonRouteCppFrontier`.** -/
theorem routeCppConstTermLift_ge2_of_commonFrontier
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (Fr : S7CommonRouteCppFrontier p F P 𝔫 hg)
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
  routeCppConstTermLift_of_s7GeomInput P 𝔫 (s7GeomInput_of_commonFrontier Fr) R ψ₀

end CommonFrontier

end Lib.HilbertModularForms.Silliman.ConstTerm
