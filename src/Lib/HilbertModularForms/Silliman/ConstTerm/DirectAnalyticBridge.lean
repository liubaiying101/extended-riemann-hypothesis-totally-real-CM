module

public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonFrontier
import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermLiftFromInput
import Lib.HilbertModularForms.Silliman.ConstTerm.ExtRingReduced
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.MemFormsOverChar

/-!
# Direct Koecher Analytic Bridge for Constant-Term Lifting (`g ≥ 2`)

Establishes `formsOverChar` membership and `constTermMap` matching via the Koecher principle
without surjective complex GAGA (`ComponentGAGAData` / `RouteCppComponentGAGAInput`):

For `2 ≤ Module.finrank ℚ F`, given `hLat : IntegralLatticeFullProp` and, for each
`ψ'`-eigenform section `s ∈ Γ(ℒ^{⊗ q} ⊗ ℰ r, ⊤)` and complex embedding `φ' : R' →+* ℂ`, a
holomorphic `Gamma P 𝔫 c`-invariant component family `fComp` matching:
1. the `diamond 𝔫 𝔞` eigenvalue `(φ' ∘ ψ')(rayClassMk 𝔫 𝔞)`,
2. `qExp P k (ofComponents P k 𝔫 fComp) = QExpansion.map φ' (qExpSec q r s)`, and
3. `constTermMap P p k 𝔫 (ofComponents P k 𝔫 fComp) = φ' ∘ (uScale (φ r s))`,

the Koecher principle (`koecher_isBigO_slash_of_Gamma`) places
`ofComponents P k 𝔫 fComp ∈ ModularFormsChar k 𝔫 (φ' ∘ ψ')`, so `mem_formsOverChar_of_integral_classical`
gives `qExpSec q r s ∈ formsOverChar P k 𝔫 R' ψ'` and `qExp_injOn` yields
`constTermMap P p k 𝔫 f = φ' ∘ (uScale (φ r s))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.GAGA
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section DirectAnalyticBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **GAGA-Free Direct Analytic Specialization (`2 ≤ [F : ℚ]`):**
any `q : QExpansion F (extRing E R)` whose complex specializations `QExpansion.map φ' q` match
`qExp P k (ofComponents P k 𝔫 fComp)` for holomorphic `Gamma P 𝔫 c`-invariant `φ' ∘ ψ'`-eigenform
components `fComp` automatically lies in `formsOverChar P k 𝔫 (extRing E R) ψ'` via the Koecher
principle (`koecher_isBigO_slash_of_Gamma`) + `hLat : IntegralLatticeFullProp` (ZERO surjective
GAGA needed!). -/
theorem mem_formsOverChar_extRing_of_holo_components
    {p : ℕ} [Fact p.Prime] (hg : 2 ≤ Module.finrank ℚ F) (E : UnramifiedPadicExt p)
    (P : PolarizationData F) {k : ℤ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hFull : IntegralLatticeFull P k 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ' : NarrowRayClassGroup 𝔫 →* (extRing E R)ˣ)
    (q : QExpansion F (extRing E R))
    (hspec : ∀ φ' : extRing E R →+* ℂ,
      ∃ fComp : NarrowClassGroup F → HilbertHalfSpace F → ℂ,
        (∀ c, IsHolomorphic (fComp c)) ∧
        (∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (fComp c) = fComp c) ∧
        (∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
          diamond 𝔫 𝔞 (ofComponents P k 𝔫 fComp) =
            (((Units.map φ'.toMonoidHom).comp ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂˣ) : ℂ) •
              ofComponents P k 𝔫 fComp) ∧
        qExp P k (ofComponents P k 𝔫 fComp) = QExpansion.map φ' q) :
    q ∈ formsOverChar P k 𝔫 (extRing E R) ψ' := by
  refine mem_formsOverChar_of_integralLatticeFull P 𝔫 hFull
    (complex_separates_extRing E R) ψ' q fun φ' ↦ ?_
  obtain ⟨fComp, hholo, hgam, hdia, hq⟩ := hspec φ'
  let ψℂ := (Units.map φ'.toMonoidHom).comp ψ'
  let f : AdelicFn F := ofComponents P k 𝔫 fComp
  have hf_mod : f ∈ ModularForms k (K1 𝔫) :=
    ofComponents_mem_ModularForms P hgam hholo fun c ↦
      koecher_isBigO_slash_of_Gamma hg P (hholo c) (hgam c)
  have hf_char : f ∈ ModularFormsChar k 𝔫 ψℂ := by
    refine Submodule.mem_inf.mpr ⟨hf_mod, ?_⟩
    rw [Submodule.mem_iInf]
    intro 𝔞
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact hdia 𝔞
  rw [mem_qExpImage_iff _ _ ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))]
  exact ⟨f, hf_char, hq⟩

/-- **GAGA-Free Constant-Term Matching (`2 ≤ [F : ℚ]`):**
if `f ∈ ModularFormsChar k 𝔫 ψℂ` and a holomorphic `Gamma P 𝔫 c`-invariant component family
`fComp` share the same `q`-expansion `qExp P k`, then `f = ofComponents P k 𝔫 fComp` by
`qExp_injOn` + Koecher, hence their `constTermMap`s coincide identically. -/
theorem constTermMap_eq_of_holo_components
    {p : ℕ} (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψℂ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F} (hf : f ∈ ModularFormsChar k 𝔫 ψℂ)
    {fComp : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hholo : ∀ c, IsHolomorphic (fComp c))
    (hgam : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (fComp c) = fComp c)
    (hq : qExp P k f = qExp P k (ofComponents P k 𝔫 fComp)) :
    constTermMap P p k 𝔫 f = constTermMap P p k 𝔫 (ofComponents P k 𝔫 fComp) := by
  have hf_mod : f ∈ ModularForms k (K1 𝔫) := (Submodule.mem_inf.mp hf).1
  have hfc_mod : ofComponents P k 𝔫 fComp ∈ ModularForms k (K1 𝔫) :=
    ofComponents_mem_ModularForms P hgam hholo fun c ↦
      koecher_isBigO_slash_of_Gamma hg P (hholo c) (hgam c)
  rw [qExp_injOn P k 𝔫 hf_mod hfc_mod hq]

/-- **GAGA-Free Unified Common-Base Route C++ Frontier (`S7`, `g ≥ 2`):**
identical to `S7CommonRouteCppFrontier` except `gagaSpec` is replaced by direct holomorphic
component evaluation `holoSpec` (zero surjective `compGAGA` required!). -/
structure S7DirectRouteCppFrontier (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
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
  holoSpec : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
      [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (hpos)
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) (q : ℕ) (r : Fin bdryData.m),
    let R' := extRing levelCover.E R
    let B := bdryData.toBaseChangeInput R hpos
    let k : ℤ := (2 * (bdryData.m * q + r.1) + 1 : ℤ)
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
        ∃ fComp : NarrowClassGroup F → HilbertHalfSpace F → ℂ,
          (∀ c, IsHolomorphic (fComp c)) ∧
          (∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (fComp c) = fComp c) ∧
          (∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
            diamond 𝔫 𝔞 (ofComponents P k 𝔫 fComp) =
              (((Units.map φ'.toMonoidHom).comp ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂˣ) : ℂ) •
                ofComponents P k 𝔫 fComp) ∧
          qExp P k (ofComponents P k 𝔫 fComp) = QExpansion.map φ' (qExpSec R hpos q r s) ∧
          constTermMap P p k 𝔫 (ofComponents P k 𝔫 fComp) =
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

attribute [instance] S7DirectRouteCppFrontier.instNeZeroMAux

/-- Assembles `S7GeomInput p F P 𝔫` directly from `S7DirectRouteCppFrontier` (ZERO `compGAGA`). -/
def s7GeomInput_of_directFrontier {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {hg : 2 ≤ Module.finrank ℚ F} (Fr : S7DirectRouteCppFrontier p F P 𝔫 hg) :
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
        refine mem_formsOverChar_extRing_of_holo_components hg Fr.levelCover.E P
          𝔫 (Fr.hLat F P _ (by exact_mod_cast hk2) 𝔫).1 R _ (Fr.qExpSec R hpos q r s) fun φ' ↦ ?_
        obtain ⟨fComp, hholo, hgam, hdia, hq, _⟩ :=
          Fr.holoSpec R hpos ψ₀ q r s hk2 ha_eig φ'
        exact ⟨fComp, hholo, hgam, hdia, hq⟩
      hconstSec := fun q r s hk2 ha_eig φ' f hf hq ↦ by
        obtain ⟨fComp, hholo, hgam, _, hqI, hconstI⟩ :=
          Fr.holoSpec R hpos ψ₀ q r s hk2 ha_eig φ'
        have h1 := constTermMap_eq_of_holo_components (p := p) hg P hf hholo hgam (hq.trans hqI.symm)
        exact h1.trans hconstI }

/-- **GAGA-Free `g ≥ 2` Odd-Weight Constant-Term Lifting Theorem:**
discharges the `g ≥ 2` odd-weight constant-term lifting seam directly from
`S7DirectRouteCppFrontier` (ZERO surjective `compGAGA` required!). -/
theorem routeCppConstTermLift_ge2_of_directFrontier
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (Fr : S7DirectRouteCppFrontier p F P 𝔫 hg)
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
  routeCppConstTermLift_of_s7GeomInput P 𝔫 (s7GeomInput_of_directFrontier Fr) R ψ₀

end DirectAnalyticBridge

end Lib.HilbertModularForms.Silliman.ConstTerm
