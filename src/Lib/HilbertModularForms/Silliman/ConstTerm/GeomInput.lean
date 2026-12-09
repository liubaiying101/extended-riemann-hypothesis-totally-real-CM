module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimTwoReflexiveCoherence
public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedStalkSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBoundarySheaf
public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitSegreQuotient
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Mathlib.Tactic.HaveI
import Lib.BrumerStark.AxiomDefs

/-!
# Isolated Geometric Input Interface `S7GeomInput`

Isolates the geometric inputs for `g ≥ 2` (`1 < Module.finrank ℚ F`):
1. `S7LevelCoverInput`: unramified extension `E : UnramifiedPadicExt p`, reduced normal cover `Y'`
   over `E.O'` with finite `Γ̃`-action (`H₁ ◁ Γ̃`, `Γ̃ ⧸ H₁ ≃* NarrowRayClassGroup 𝔫`) and
   finite morphism `f_theta : Y' ⟶ Proj(E.O'[X_σ])` (used by `OrbitSegreQuotient` and
   `NormBundlePullback`).
2. `S7BaseChangeInput`: flat base change to `R' := extRing E R` of the projective quotient
   `Y_{R'} ↪ Proj(Sym_{R'} M)`, even-weight ample norm bundle `ℒ`, coherent `H₁`-invariant sheaves
   `ℰ r` (`r : Fin m`, built via `CodimTwoReflexiveCoherence`), boundary closed immersion
   `iBdry : Spec A_bdry ⟶ Y_{R'}` (`iBdry^* ℒ ≅ 𝒪_Z`, constant global sections via
   `GlobalSectionsConstant`), boundary `C_pkSpace` modules `M_bdry r`, and `G_dia`-equivariant
   restriction maps `φ r : ℰ r ⟶ cuspSkyscraperSheaf iBdry (M_bdry r)`.
3. `S7CuspStalkInput`: formal cusp-stalk identifications with `FormalRingQ0Lat` at all
   points `y ∈ Set.range iBdry.base` (both closed char-`p` and generic char-`0` points).
4. `S7AnalyticBridgeInput`: `G_dia`-equivariant cusp unit rescaling `uScale` (from `Norm(φ_K)`)
   and `q`-expansion / `constTermMap` bridge on `Γ(ℒ^{⊗ q} ⊗ ℰ r, ⊤)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory MvPolynomial NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Input 1 (`LevelCoverConstruction`):** reduced level cover `Y'` over an unramified `ℤ_[p]`-DVR
`E.O'` with finite group `Γ̃`, normal subgroup `H₁ ◁ Γ̃` (`Γ̃ ⧸ H₁ ≃* NarrowRayClassGroup 𝔫`),
and a non-equivariant finite morphism `f_theta : Y' ⟶ Proj(E.O'[X_σ])`. -/
structure S7LevelCoverInput (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (𝔫 : (Ideal (𝓞 F))⁰) : Type 1 where
  E : UnramifiedPadicExt p
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  [instDecEqG : DecidableEq G]
  H₁ : Subgroup G
  [instNormalH₁ : H₁.Normal]
  [instFintypeH₁ : Fintype H₁]
  eDia : (G ⧸ H₁) ≃* NarrowRayClassGroup 𝔫
  σ : Type
  [instFintypeσ : Fintype σ]
  Y' : Scheme.{0}
  [instReducedY' : IsReduced Y']
  sY' : Y' ⟶ Spec (.of E.O')
  σY' : G →* Aut Y'
  hσY'_over : ∀ g : G, (σY' g).asIso.hom ≫ sY' = sY'
  f_theta : Y' ⟶ Proj (homogeneousSubmodule σ E.O')
  [instFiniteF : IsFinite f_theta]
  hf_over : f_theta ≫ Proj.toSpecCoeff (homogeneousSubmodule σ E.O') = sY'

attribute [instance] S7LevelCoverInput.instGroupG S7LevelCoverInput.instFintypeG
  S7LevelCoverInput.instDecEqG S7LevelCoverInput.instNormalH₁ S7LevelCoverInput.instFintypeH₁
  S7LevelCoverInput.instFintypeσ S7LevelCoverInput.instReducedY' S7LevelCoverInput.instFiniteF

/-- **Input 2 (`BaseChange + Boundary`):** projective base-changed quotient `Y_{R'}`, even-weight
ample norm bundle `ℒ`, coherent `H₁`-invariant sheaves `ℰ r` (`r : Fin m`), closed boundary
`iBdry : Spec A_bdry ⟶ Y_{R'}` with `iBdry^* ℒ ≅ 𝒪_Z`, boundary `C_pkSpace` modules `M_bdry r`,
and `NarrowRayClassGroup 𝔫`-equivariant restriction maps `φ r`. -/
structure S7BaseChangeInput (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (𝔫 : (Ideal (𝓞 F))⁰)
    (R' : Type) [CommRing R'] [IsNoetherianRing R'] : Type 1 where
  M : Type
  [instAddM : AddCommMonoid M]
  [instModM : Module R' M]
  [instFinM : Module.Finite R' M]
  Y : Scheme.{0}
  j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' M)
  [instClosedJ : IsClosedImmersion j]
  eR' : R' →+* Γ(Y, ⊤)
  ℒ : InvertibleSheaf Y
  d : ℕ
  hd : 0 < d
  hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
    (Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' M) 1))
  m : ℕ
  hm : 0 < m
  A_bdry : Type
  [instCommRingA : CommRing A_bdry]
  [instNoethA : IsNoetherianRing A_bdry]
  [instAlgA : Algebra R' A_bdry]
  iBdry : Spec (.of A_bdry) ⟶ Y
  [instClosedZ : IsClosedImmersion iBdry]
  htrivBdry : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial _)
  h_eR'_iBdry : ∀ c : R',
    iBdry.appTop (eR' c) = (Scheme.ΓSpecIso (.of A_bdry)).inv (algebraMap R' A_bdry c)
  σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R')
  hσ_cusp_dia : ∀ (a : A_bdry) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    σ_cusp a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      σ_cusp a ⟨mkAdelicCusp 𝔫 g, hg⟩
  ℰ : Fin m → Y.Modules
  [instQcohℰ : ∀ r, (ℰ r).IsQuasicoherent]
  [instFTℰ : ∀ r, (ℰ r).IsFiniteType]
  ρℰ : ∀ r, NarrowRayClassGroup 𝔫 →* CategoryTheory.End (ℰ r)
  M_bdry : Fin m → Type
  [instAddMB : ∀ r, AddCommGroup (M_bdry r)]
  [instModA_MB : ∀ r, Module A_bdry (M_bdry r)]
  [instModR_MB : ∀ r, Module R' (M_bdry r)]
  [instTowerMB : ∀ r, IsScalarTower R' A_bdry (M_bdry r)]
  [instFinMB : ∀ r, Module.Finite A_bdry (M_bdry r)]
  ρM_bdry : ∀ r, NarrowRayClassGroup 𝔫 →* Module.End A_bdry (M_bdry r)
  eM_bdry : ∀ r, M_bdry r ≃ₗ[R'] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R'
  heM_bdry : ∀ (r : Fin m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : M_bdry r),
    (eM_bdry r (ρM_bdry r (rayClassMk (narrowRayModulus 𝔫) 𝔞) x)).1 =
      diamondCusp 𝔫 𝔞 R' (eM_bdry r x).1
  heM_bdry_A : ∀ (r : Fin m) (a : A_bdry) (x : M_bdry r),
    eM_bdry r (a • x) = cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp a) (eM_bdry r x)
  φ : ∀ r, ℰ r ⟶ cuspSkyscraperSheaf iBdry (M_bdry r)
  hφ : ∀ r, SheafEquivariant (ρℰ r) (cuspSkyscraperAction iBdry (ρM_bdry r)) (φ r)

attribute [instance] S7BaseChangeInput.instAddM S7BaseChangeInput.instModM
  S7BaseChangeInput.instFinM S7BaseChangeInput.instClosedJ S7BaseChangeInput.instCommRingA
  S7BaseChangeInput.instNoethA S7BaseChangeInput.instAlgA S7BaseChangeInput.instClosedZ
  S7BaseChangeInput.instQcohℰ S7BaseChangeInput.instFTℰ S7BaseChangeInput.instAddMB
  S7BaseChangeInput.instModA_MB S7BaseChangeInput.instModR_MB S7BaseChangeInput.instTowerMB
  S7BaseChangeInput.instFinMB

/-- **Input 3 (`CuspStalkUnramified`, `rc-s2`):** formal `FormalRingQ0Lat` cusp-stalk charts at
every point `y ∈ Set.range B.iBdry.base` (both closed char-`p` and generic char-`0` points),
with global sections acting via `constHom` (discharged by `GlobalSectionsConstant`). -/
structure S7CuspStalkInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    (B : S7BaseChangeInput p 𝔫 R') (r : Fin B.m) (y : B.Y) : Type 1 where
  I : Type
  L : I → Submodule ℤ F
  M_hi : I → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hL : ∀ i, L i ≤ ((M_hi i : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U : I → Subgroup (𝓞 F)ˣ
  hU : ∀ i, U i ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ i, ∀ u ∈ U i, ∀ ν ∈ L i, ((u : (𝓞 F)ˣ) : F) * ν ∈ L i
  R_i : I → Type
  [instCommRingRi : ∀ i, CommRing (R_i i)]
  σ : ∀ i, Γ(B.Y, ⊤) →+* R_i i
  ρFR : NarrowRayClassGroup 𝔫 →* AddMonoid.End
    (∀ i, FormalRingQ0Lat (L i) (M_hi i) (hL i) (U i) (hU i) (hUL i) (R_i i))
  ρR : NarrowRayClassGroup 𝔫 →* AddMonoid.End (∀ i, R_i i)
  hconst_eq : ∀ g (x : ∀ i, R_i i) i,
    (ρFR g (fun j ↦ formalRingQ0LatConstSplit (L := L j) (M_hi := M_hi j) (hL := hL j)
      (U := U j) (hU := hU j) (hUL := hUL j) (R_i j) (x j)) i).1.1 =
      FormalQSeries.constHom ((ρR g x) i)
  eℰ : AdicCompletion (IsLocalRing.maximalIdeal (B.Y.presheaf.stalk y)) ((B.ℰ r).presheaf.stalk y) ≃+
    (∀ i, FormalRingQ0Lat (L i) (M_hi i) (hL i) (U i) (hU i) (hUL i) (R_i i))
  e𝒬 : AdicCompletion (IsLocalRing.maximalIdeal (B.Y.presheaf.stalk y))
    ((cuspSkyscraperSheaf B.iBdry (B.M_bdry r)).presheaf.stalk y) ≃+ (∀ i, R_i i)
  heℰ_smul : ∀ (a : Γ(B.Y, ⊤)) x i,
    (eℰ (globalToCompletedStalk B.Y y a • x) i).1.1 =
      FormalQSeries.constHom (σ i a) * (eℰ x i).1.1
  he𝒬_smul : ∀ (a : Γ(B.Y, ⊤)) x i,
    e𝒬 (globalToCompletedStalk B.Y y a • x) i = σ i a * e𝒬 x i
  heℰ_eq : ∀ g x, eℰ (adicCompletionAction _ (stalkAction y (B.ρℰ r)) g x) = ρFR g (eℰ x)
  he𝒬_eq : ∀ g x,
    e𝒬 (adicCompletionAction _ (stalkAction y (cuspSkyscraperAction B.iBdry (B.ρM_bdry r))) g x) =
      ρR g (e𝒬 x)
  hcomm : ∀ x i,
    FormalQSeries.constCoeffHom (eℰ x i).1.1 = e𝒬 (AdicCompletion.map _ ((B.φ r).stalkₗ y) x) i

attribute [instance] S7CuspStalkInput.instCommRingRi

/-- Completed-stalk `Γ(B.Y, ⊤)`-linear `NarrowRayClassGroup 𝔫`-equivariant splitting of `B.φ r` at
`y` (the only consequence of `S7CuspStalkInput` consumed downstream). -/
def S7BaseChangeInput.CuspSplit {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    (B : S7BaseChangeInput p 𝔫 R') (r : Fin B.m) (y : B.Y) : Prop :=
  HasCompletedStalkSplit (B.ρℰ r) (cuspSkyscraperAction B.iBdry (B.ρM_bdry r)) (B.φ r) y

/-- A formal `FormalRingQ0Lat` cusp chart yields the completed-stalk splitting. -/
theorem S7CuspStalkInput.cuspSplit {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    {B : S7BaseChangeInput p 𝔫 R'} {r : Fin B.m} {y : B.Y} (S : S7CuspStalkInput B r y) :
    B.CuspSplit r y :=
  exists_hsplit_at_cusp_of_formalRingQ0Lat B.iBdry (B.ρℰ r) (tildeAction (B.ρM_bdry r))
    (B.φ r) y S.L S.M_hi S.hL S.U S.hU S.hUL S.R_i S.σ S.ρFR S.ρR S.hconst_eq
    S.eℰ S.e𝒬 S.heℰ_smul S.he𝒬_smul S.heℰ_eq S.he𝒬_eq S.hcomm

/-- Canonical `Γ(B.Y, ⊤)`-linear `NarrowRayClassGroup 𝔫`-equivariant boundary equivalence
`C_pkSpace p (2*(B.m*q+r)+1) 𝔫 R' ≃ₗ[Γ(B.Y, ⊤)] Γ(B.ℒ^{⊗ q} ⊗ 𝒬_r, ⊤)` incorporating the
`G_dia`-equivariant cusp unit rescaling `uScale`. -/
def cuspBdryEquiv {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    (B : S7BaseChangeInput p 𝔫 R') (r : Fin B.m)
    (uScale : ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' ≃ₗ[R'] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
    (_huScale_eq : ∀ q (g : NarrowRayClassGroup 𝔫) x,
      uScale q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g x) =
        diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g (uScale q x))
    (huScale_A : ∀ q (a : B.A_bdry) x,
      uScale q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) x) =
        cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) (uScale q x))
    (q : ℕ) :
    letI : Module Γ(B.Y, ⊤) (C_pkSpace p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 R') :=
      cuspGlobalModule (2 * (B.m * q + r.1) + 1 : ℤ) B.iBdry B.σ_cusp
    C_pkSpace p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 R' ≃ₗ[Γ(B.Y, ⊤)]
      Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ cuspSkyscraperSheaf B.iBdry (B.M_bdry r), ⊤) :=
  cuspBdryEquivExplicit r B.iBdry B.ℒ B.htrivBdry (B.eM_bdry r) B.σ_cusp
    (B.heM_bdry_A r) uScale huScale_A q

/-- **Input 4 (`NormThetaComparison` + `S10AlgebraicAnalyticBridge`):** `G_dia`-equivariant cusp
unit rescaling `uScale` (from `Norm(φ_K)`) together with the `q`-expansion and `constTermMap`
bridge on `Γ(B.ℒ^{⊗ q} ⊗ B.ℰ r, ⊤)`. -/
structure S7AnalyticBridgeInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    (ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ) (B : S7BaseChangeInput p 𝔫 R') : Type 1 where
  uScale : ∀ r : Fin B.m,
    ℕ → C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' ≃ₗ[R'] C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R'
  huScale_eq : ∀ (r : Fin B.m) (q : ℕ) (g : NarrowRayClassGroup 𝔫) x,
    uScale r q (diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g x) =
      diamondCuspAction p (2 * r.1 + 1 : ℤ) 𝔫 R' g (uScale r q x)
  huScale_A : ∀ (r : Fin B.m) (q : ℕ) (a : B.A_bdry) x,
    uScale r q (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) x) =
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp a) (uScale r q x)
  qExpSec : ∀ (q : ℕ) (r : Fin B.m),
    Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) → QExpansion F R'
  hqExpSec_mem : ∀ (q : ℕ) (r : Fin B.m)
    (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
    2 ≤ 2 * (B.m * q + r.1) + 1 →
    (∀ g : NarrowRayClassGroup 𝔫,
      sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
        B.eR' (ψ' g : R') • s) →
    qExpSec q r s ∈ formsOverChar P (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 R' ψ'
  hconstSec : ∀ (q : ℕ) (r : Fin B.m)
    (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
    2 ≤ 2 * (B.m * q + r.1) + 1 →
    (∀ g : NarrowRayClassGroup 𝔫,
      sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
        B.eR' (ψ' g : R') • s) →
    ∀ (φ' : R' →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 ((Units.map φ'.toMonoidHom).comp ψ') →
      qExp P (2 * (B.m * q + r.1) + 1 : ℤ) f = QExpansion.map φ' (qExpSec q r s) →
      constTermMap P p (2 * (B.m * q + r.1) + 1 : ℤ) 𝔫 f =
        φ' ∘ ((cuspBdryEquiv B r (uScale r) (huScale_eq r) (huScale_A r) q).symm
          (((sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)).1

/-- Complete isolated geometric input package for Track `S7` (`g ≥ 2`, `1 < finrank ℚ F`),
parametrised over nontrivial finite flat reduced `ℤ_[p]`-algebras `R` with positive unit norm
condition `hpos` (automatically extracted from `IsAdmissibleWeight`). -/
structure S7GeomInput (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Type 2 where
  levelCover : S7LevelCoverInput p F 𝔫
  baseChange : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R],
    (∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) →
    S7BaseChangeInput p 𝔫 (extRing levelCover.E R)
  cuspSplit : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin (baseChange R hpos).m) (y : (baseChange R hpos).Y),
    y ∈ Set.range (baseChange R hpos).iBdry.base →
    (baseChange R hpos).CuspSplit r y
  analyticBridge : ∀ (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ),
    let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
      ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
    let ψ' : NarrowRayClassGroup 𝔫 →* (extRing levelCover.E R)ˣ :=
      (Units.map (algebraMap R (extRing levelCover.E R)).toMonoidHom).comp ψ
    S7AnalyticBridgeInput P ψ' (baseChange R hpos)

end Lib.HilbertModularForms.Silliman.ConstTerm
