module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossComponentIsog
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossOrbitIdealRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ExplicitGlueIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitDiamondRep
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitGenericPt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLin
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossComponentIsogBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeExtensionSpec
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Mathlib.Tactic.HaveI

/-!
# Unconditional `OrbitHodgeLinInput`, `(ω₀ o, lin₀ o)`, and Cross-Component Factor Hodge Isos

For `U := mkTrueSetup P p 𝔫` and every orbit index `o : OrbitIndex 𝔫`:
1. `mkOrbitHodgeLinInput`: instantiates `OrbitHodgeLinInput` on
   `W := (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme`.
2. `orbitω₀` & `orbitLin₀`: unconditional Hodge invertible sheaf and `OrbitG0`-linearization
   via `mkOrbitHodgeLinearization`.
3. `orbitFactorHodgeIso`: explicit isomorphism `(orbToAug U.G 𝔫 o j)^* ω_{c_j} ≅ (orbitω₀ U o).obj`
   for every factor `j : OrbitG0 × OrbitQ` (cross-component `c₀ ↔ c_j` via `CrossComponentIsog`
   and `HodgeExtensionSpec.exists_hodgeIso_extension_of_autInvariant_spec`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section OrbitHodgeLinInst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime]

/-- Complex embedding on the function field of `(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme`
matching `yOrbAbelianPtμ`. -/
@[instance_reducible] def orbitFuncFieldAlg {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) :
    @Algebra ↥(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme.functionField ℂ
      Field.toCommRing.toCommSemiring _ :=
  (exists_functionField_alg_of_genericPoint (yOrbAbelianPtμ U.G 𝔫 c₀)
    ⟨specCPt, yOrbAbelianPtμ_genericPoint U.G 𝔫 c₀⟩).choose

theorem orbitGenericComplexPt_eq {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) :
    letI := orbitFuncFieldAlg U c₀
    genericComplexPt (specFunctionFieldIso (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme) =
      yOrbAbelianPtμ U.G 𝔫 c₀ := by
  dsimp only [genericComplexPt]
  exact (exists_functionField_alg_of_genericPoint (yOrbAbelianPtμ U.G 𝔫 c₀)
    ⟨specCPt, yOrbAbelianPtμ_genericPoint U.G 𝔫 c₀⟩).choose_spec

lemma isUnit_card_base_on_yOrb {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    (c₀ : NarrowClassGroup F) :
    IsUnit (Nat.card (RMLevelIndex (P.t c₀) (U.G.e c₀) (U.G.r c₀ * U.G.r c₀ * 1)) : U.G.OGlob) :=
  U.G.isUnit_card_base c₀

/-- `orbToAbelian` at `(1, 1)` transported along `orbitClass_one 𝔫 c₀` to `(U.G.X c₀).U_ab`. -/
def orbToAbelian₀ {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) :
    (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme ⟶
      (U.G.X (orbitBaseClass 𝔫 o)).U_ab.toScheme :=
  orbToAbelian U.G 𝔫 o (1, 1) ≫
    eqToHom (congrArg (fun c ↦ (U.G.X c).U_ab.toScheme) (orbitClass_one 𝔫 (orbitBaseClass 𝔫 o)))

lemma etaU_comp_eqToHom {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫)
    {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂) (τ : HilbertHalfSpace F) :
    (U.G.X c₁).ηU τ ≫ eqToHom (congrArg (fun c ↦ (U.G.X c).U_ab.toScheme) hc) = (U.G.X c₂).ηU τ := by
  subst hc; exact Category.comp_id _

lemma orbToAbelian₀_genericPt {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) :
    let c₀ := orbitBaseClass 𝔫 o
    letI := orbitFuncFieldAlg U c₀
    genericComplexPt (specFunctionFieldIso (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme) ≫
        orbToAbelian₀ U o =
      (U.G.X c₀).ηU (yOrbTauμ U.G 𝔫 c₀) := by
  let c₀ := orbitBaseClass 𝔫 o
  let τ₁ := yOrbTauμ U.G 𝔫 c₀
  dsimp only [orbToAbelian₀]
  rw [orbitGenericComplexPt_eq U c₀, ← Category.assoc, yOrbAbelianPtμ_comp_orbToAbelian,
    etaU_comp_eqToHom U (orbitClass_one 𝔫 c₀)]
  dsimp only [orbitElem]
  rw [orbitRep_one, one_mul]
  have hker : orbitG0Rep U.G 𝔫 c₀ 1 ∈ orbitCore U.G 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, mk_orbitG0Rep]
  obtain ⟨s, hs, γ_c, hγ_c, hEq⟩ :=
    orbitCoreSubgroup_conj_decomp P 𝔫 c₀ (orbitPrincipalSubgroup U.G 𝔫) hker 1
  rw [orbitRep_one, one_mul, inv_one, mul_one] at hEq
  rw [orbitClass_one] at hγ_c
  rw [hEq, mul_smul, posCongrScalar_smul_eq 𝔫 hs]
  exact (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P (U.G.he c₀) odd_one (U.G.hr c₀)
    (U.G.hr3 c₀) (U.G.hpad c₀) (U.G.i c₀) 𝔫 (U.G.isUnit_card_base c₀) (U.G.X c₀) hγ_c τ₁).1

/-- Unconditional `OrbitHodgeLinInput` on `(yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme`. -/
def mkOrbitHodgeLinInput {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) :
    let c₀ := orbitBaseClass 𝔫 o
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI := U.G.instFin1 c₀
    letI := U.G.instFin2 c₀
    letI := orbitFuncFieldAlg U c₀
    OrbitHodgeLinInput P (U.G.he c₀) odd_one (U.G.hr c₀) (U.G.hr3 c₀) (U.G.hpad c₀)
      (U.G.i c₀) 𝔫 (isUnit_card_base_on_yOrb U c₀) (U.G.X c₀)
      (orbToAbelian₀ U o) (yOrbAbelianActμ U.G 𝔫 c₀)
      (specFunctionFieldIso (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme) := by
  let c₀ := orbitBaseClass 𝔫 o
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI := U.G.instFin1 c₀
  letI := U.G.instFin2 c₀
  letI := orbitFuncFieldAlg U c₀
  let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
  let eSpec := specFunctionFieldIso W
  have hη_pt : genericComplexPt eSpec = yOrbAbelianPtμ U.G 𝔫 c₀ := orbitGenericComplexPt_eq U c₀
  let τ₁ := yOrbTauμ U.G 𝔫 c₀
  refine
    { τ₁ := τ₁
      hη₀ := orbToAbelian₀_genericPt U o
      𝔞 := orbDiaIdeal U c₀
      h𝔞_ne := orbDiaIdeal_ne_bot U c₀
      hN_unit := fun h ↦
        isUnit_absNorm_orbDiaIdeal_over_OGlob U c₀
          ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀) h
      γ := orbDiaMat U c₀
      hγ_plus := orbDiaMat_mem_GL2Plus U c₀
      hlat := orbDiaMat_lat U c₀
      hη_act := fun h ↦ by
        dsimp only [orbToAbelian₀]
        rw [hη_pt, Category.assoc, ← Category.assoc (yOrbAbelianActμ U.G 𝔫 c₀ h⁻¹).asIso.hom,
          yOrbAbelianActμ_comp_orbToAbelian, ← Category.assoc, yOrbAbelianPtμ_comp_orbToAbelian,
          etaU_comp_eqToHom U (orbitClass_one 𝔫 c₀)]
        dsimp only [orbitElem]
        rw [one_mul, orbitRep_one, one_mul, orbDiaMat_smul_eq U c₀ h τ₁]
      h_one_decomp := orbDia_one_decomp U c₀
      h_mul_decomp := orbDia_mul_decomp U c₀ }

/-- Unconditional per-orbit Hodge invertible sheaf `ω₀ o` on
`(yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme`. -/
def orbitω₀ {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) :
    InvertibleSheaf (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme :=
  letI := orbitFuncFieldAlg U (orbitBaseClass 𝔫 o)
  (mkOrbitHodgeLinInput U o).ω₀

/-- Unconditional `OrbitG0`-linearization `lin₀ o` of `orbitω₀ U o`. -/
def orbitLin₀ {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫) :
    SheafLinearization (yOrbAbelianActμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (orbitω₀ U o).obj :=
  letI := orbitFuncFieldAlg U (orbitBaseClass 𝔫 o)
  mkOrbitHodgeLinearization (mkOrbitHodgeLinInput U o)

/-- Ideal-torsion quotient data over `W` for the cross-component orbit family. -/
def crossOrbitQuotient
    {P₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ : ℕ} {e₁ : F} {he₁ : IsOddPolChoice P₁ p0₁ e₁}
    {n₁ r : ℕ} {hn₁ : Odd n₁} {hr : Odd r} {hr1 : 1 < r} {i₁ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r * r * n₁))]
    [Finite (RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁)))]
    {OGlob : Type} [CommRing OGlob] {ιO : OGlob →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr hr1 i₁ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr hr1 i₁ ιO C₁)
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    (u₀ : W ⟶ X₁.U_ab.toScheme) {𝔞_j : Ideal (𝓞 F)} (h𝔞_j : 𝔞_j ≠ ⊥)
    (hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤))) :
    let g := Module.finrank ℚ F
    let A₀ := (rmAbelianScheme X₁).baseChange u₀
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g A₀.toOver.hom := smooth_baseChange _ g u₀
    QuotientAbelianData g
      (idealTorsion A₀ (rmActionBaseChange (rmActionOfConcreteFamily X₁) u₀) 𝔞_j h𝔞_j hN_j) A₀
      (idealTorsionι A₀ (rmActionBaseChange (rmActionOfConcreteFamily X₁) u₀) 𝔞_j h𝔞_j hN_j) :=
  let g := Module.finrank ℚ F
  let A₀ := (rmAbelianScheme X₁).baseChange u₀
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  haveI : SmoothOfRelativeDimension g A₀.toOver.hom := smooth_baseChange _ g u₀
  idealQuotient g A₀ (rmActionBaseChange (rmActionOfConcreteFamily X₁) u₀)
    (rmConcreteFamilyFiberClosedInProjSpace X₁ u₀) 𝔞_j h𝔞_j hN_j

/-- Existence of an `Aut(ℂ/W.functionField)`-invariant complex abelian-scheme isomorphism
`Q₀|_{η} ≅ A_j|_{η}` for a cross-component orbit factor. -/
theorem crossOrbitHodgeIso_autInv
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r n₂ : ℕ} {hn₁ : Odd n₁} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1)
    {hn₂ : Odd n₂} {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r * r * n₁))] [Finite (RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r * r * n₂))] [Finite (RMLevelIndex P₂ e₂ (r ^ i₂ * (r * r * n₂)))]
    {OGlob : Type} [CommRing OGlob] [IsDomain OGlob] [IsNoetherianRing OGlob]
    [TauCeti.Ring.IsUniversallyJapanese OGlob] {ιO : OGlob →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r * r * n₁)) : OGlob))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r * r * n₂)) : OGlob))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr (by omega) i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [Algebra ↥W.functionField ℂ] (eSpec : Spec W.functionField ≅ Spec (.of ↥W.functionField))
    (u₀ : W ⟶ X₁.U_ab.toScheme) (u_j : W ⟶ X₂.U_ab.toScheme)
    (τ₁ : HilbertHalfSpace F) {γ_j : GL (Fin 2) F} (hγ_j : γ_j ∈ GL2Plus F)
    {𝔞_j : Ideal (𝓞 F)} (h𝔞_j : 𝔞_j ≠ ⊥)
    (hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤)))
    (hlat_j : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ_j⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞_j • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hη₀ : genericComplexPt eSpec ≫ u₀ = X₁.ηU τ₁)
    (hη_j : genericComplexPt eSpec ≫ u_j = X₂.ηU (γ_j • τ₁)) :
    let Q₀ := crossOrbitQuotient X₁ u₀ h𝔞_j hN_j
    let A_j := (rmAbelianScheme X₂).baseChange u_j
    ∃ eℂ : Q₀.quotient.baseChange (genericComplexPt eSpec) ≅ A_j.baseChange (genericComplexPt eSpec),
      ∀ σ : ℂ ≃ₐ[↥W.functionField] ℂ,
        semilinearFiberAut Q₀.quotient (autSpec_comp_genericComplexPt eSpec σ) ≫
            (AbelianScheme.toOverHom eℂ.hom).left =
          (AbelianScheme.toOverHom eℂ.hom).left ≫
            semilinearFiberAut A_j (autSpec_comp_genericComplexPt eSpec σ) := by
  intro Q₀ A_j
  let τ_j := γ_j • τ₁
  obtain ⟨φ, φ_d, hM, _, _, _, _, hφ_exp, _, hφ_l, hφ_r, hker⟩ :=
    exists_rm_moebius_ideal_isogeny_cross (hr3₁ := hr3) (hr3₂ := hr3)
      hpad hpad hT₁ hT₂ X₁ X₂ hγ_j h𝔞_j hlat_j τ₁
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₀ (genericComplexPt eSpec) ≪≫
    eqToIso (congrArg (rmAbelianScheme X₁).baseChange hη₀)
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u_j (genericComplexPt eSpec) ≪≫
    eqToIso (congrArg (rmAbelianScheme X₂).baseChange hη_j)
  obtain ⟨eℂ₀, heℂ₀⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex_cross X₁ X₂ u₀
    (genericComplexPt eSpec) hη₀ Q₀ φ φ_d hM hφ_l hφ_r hker
  refine ⟨eℂ₀ ≪≫ eA₂.symm, fun σ ↦ ?_⟩
  have heℂ :
      AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (genericComplexPt eSpec) Q₀.π ≫
          (eℂ₀ ≪≫ eA₂.symm).hom ≫ eA₂.hom) = AbelianScheme.toOverHom eA₁.hom ≫ φ := by
    rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, eA₂.inv_hom_id, Category.comp_id]
    exact heℂ₀
  let p₁_K : Spec (.of ↥W.functionField) ⟶ X₁.U_ab.toScheme :=
    eSpec.inv ≫ genericPt W ≫ u₀
  have hp₁ : specAlgMap ↥W.functionField ℂ ≫ p₁_K = X₁.ηU τ₁ := by
    dsimp only [p₁_K]; rw [← Category.assoc, ← Category.assoc]; exact hη₀
  have hσ₂ : New.specMap σ.toRingHom ≫ X₂.ηU τ_j = X₂.ηU τ_j := by
    rw [← hη_j, ← Category.assoc, autSpec_comp_genericComplexPt eSpec σ]
  have hφ_comm :
      have hσ₁ : New.specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by
        rw [← hp₁, ← Category.assoc]; exact congrArg (· ≫ p₁_K) (autSpec_hom_specAlgMap σ)
      (X₁.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X₂.fiberMap hσ₂).left :=
    fiberMap_comm_rm_moebius_isogeny_cross (hr3 := hr3) hpad hT₁ hT₂
      X₁ X₂ p₁_K hγ_j h𝔞_j hlat_j hp₁ σ hσ₂ φ hφ_exp
  exact autInvariant_idealQuotient_iso_cross X₁ X₂ u₀ u_j (genericComplexPt eSpec)
    hη₀ hη_j Q₀ (eℂ₀ ≪≫ eA₂.symm) φ heℂ (autSpec_comp_genericComplexPt eSpec σ) hφ_comm

/-- Global Hodge line isomorphism `globalHodgeLine W A_j g ≅ globalHodgeLine W A₀ g` from cross-component
ideal-torsion data. -/
def crossOrbitHodgeIsoAux
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r n₂ : ℕ} {hn₁ : Odd n₁} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1)
    {hn₂ : Odd n₂} {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r * r * n₁))] [Finite (RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r * r * n₂))] [Finite (RMLevelIndex P₂ e₂ (r ^ i₂ * (r * r * n₂)))]
    {OGlob : Type} [CommRing OGlob] [IsDomain OGlob] [IsNoetherianRing OGlob]
    [TauCeti.Ring.IsUniversallyJapanese OGlob] {ιO : OGlob →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r * r * n₁)) : OGlob))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r * r * n₂)) : OGlob))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr (by omega) i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    [Algebra ↥W.functionField ℂ] (eSpec : Spec W.functionField ≅ Spec (.of ↥W.functionField))
    (u₀ : W ⟶ X₁.U_ab.toScheme) (u_j : W ⟶ X₂.U_ab.toScheme)
    (τ₁ : HilbertHalfSpace F) {γ_j : GL (Fin 2) F} (hγ_j : γ_j ∈ GL2Plus F)
    {𝔞_j : Ideal (𝓞 F)} (h𝔞_j : 𝔞_j ≠ ⊥)
    (hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤)))
    (hlat_j : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ_j⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞_j • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hη₀ : genericComplexPt eSpec ≫ u₀ = X₁.ηU τ₁)
    (hη_j : genericComplexPt eSpec ≫ u_j = X₂.ηU (γ_j • τ₁)) :
    let g := Module.finrank ℚ F
    let A₀ := (rmAbelianScheme X₁).baseChange u₀
    let A_j := (rmAbelianScheme X₂).baseChange u_j
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI : SmoothOfRelativeDimension g A₀.toOver.hom := smooth_baseChange _ g u₀
    haveI : SmoothOfRelativeDimension g A_j.toOver.hom := smooth_baseChange _ g u_j
    globalHodgeLine W A_j g ≅ globalHodgeLine W A₀ g := by
  let g := Module.finrank ℚ F
  let A₀ := (rmAbelianScheme X₁).baseChange u₀
  let A_j := (rmAbelianScheme X₂).baseChange u_j
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  haveI : SmoothOfRelativeDimension g A₀.toOver.hom := smooth_baseChange _ g u₀
  haveI : SmoothOfRelativeDimension g A_j.toOver.hom := smooth_baseChange _ g u_j
  let Q₀ := crossOrbitQuotient X₁ u₀ h𝔞_j hN_j
  haveI : SmoothOfRelativeDimension g Q₀.quotient.toOver.hom := Q₀.smoothDim
  haveI : Etale (AbelianScheme.toOverHom Q₀.π).left := Q₀.etale
  have hex := crossOrbitHodgeIso_autInv (hr3 := hr3) hpad hT₁ hT₂ X₁ X₂ eSpec u₀ u_j τ₁ hγ_j h𝔞_j hN_j hlat_j hη₀ hη_j
  let hex_ext := exists_hodgeIso_extension_of_autInvariant_spec
    eSpec A_j Q₀.quotient g hex.choose hex.choose_spec
  exact hex_ext.choose_spec.choose_spec.choose ≪≫ hodgeIso_of_etaleIsog W g Q₀.π

/-- Explicit cross-component Hodge isomorphism `(orbToAug U.G 𝔫 o j)^* ω_{c_j} ≅ (orbitω₀ U o).obj`
for `U := mkTrueSetup P p 𝔫` and every `o : OrbitIndex 𝔫`, `j : OrbitG0 × OrbitQ`. -/
def orbitFactorHodgeIso (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫
    let c₀ := orbitBaseClass 𝔫 o
    let c_j := orbitClass 𝔫 c₀ j.2
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    ((InvertibleSheaf.pullback (orbToAug U.G 𝔫 o j)).obj
      (augMinCompactHodgeOpen (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j))).obj ≅
      (orbitω₀ U o).obj := by
  let U := mkTrueSetup P p 𝔫
  let c₀ := orbitBaseClass 𝔫 o
  let c_j := orbitClass 𝔫 c₀ j.2
  letI := U.G.instFin1 c₀
  letI := U.G.instFin2 c₀
  letI : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ * U.G.r c₀ * 1)) := U.G.instFin1 c_j
  letI : Fintype (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c₀ ^ U.G.i c_j * (U.G.r c₀ * U.G.r c₀ * 1))) :=
    U.G.instFin2 c_j
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  letI := orbitFuncFieldAlg U c₀
  let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
  let eSpec := specFunctionFieldIso W
  let X₁ := U.G.X c₀
  let X₂ := U.G.X c_j
  let u₀ := orbToAbelian₀ U o
  let u_j := orbToAbelian U.G 𝔫 o j
  let A₀ := (rmAbelianScheme X₁).baseChange u₀
  let A_j := (rmAbelianScheme X₂).baseChange u_j
  let g := Module.finrank ℚ F
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  haveI : SmoothOfRelativeDimension g A₀.toOver.hom := smooth_baseChange _ g u₀
  haveI : SmoothOfRelativeDimension g A_j.toOver.hom := smooth_baseChange _ g u_j
  let e_pb : ((InvertibleSheaf.pullback (orbToAug U.G 𝔫 o j)).obj
        (augMinCompactHodgeOpen X₂ (U.G.C_aug c_j) (U.G.hA3 c_j))).obj ≅
      (globalHodgeLine W A_j g).obj :=
    pullbackAugMinCompactHodgeOpenIsoGlobalHodgeLine U.G c_j (orbToAug U.G 𝔫 o j) u_j rfl
  let hex := exists_crossOrbitIdealRel U o j
  let γ_j := hex.choose
  let 𝔞_j := hex.choose_spec.choose
  have hγ_j : γ_j ∈ GL2Plus F := hex.choose_spec.choose_spec.1
  have h𝔞_j : 𝔞_j ≠ ⊥ := hex.choose_spec.choose_spec.2.1
  have hN_j : IsUnit ((Ideal.absNorm 𝔞_j : ℕ) : Γ(W, ⊤)) :=
    hex.choose_spec.choose_spec.2.2.1 ((yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbBaseμ U.G 𝔫 c₀)
  have hsmul_j : ∀ τ, γ_j • τ = orbitElem U.G 𝔫 c₀ j.1 j.2 • τ :=
    hex.choose_spec.choose_spec.2.2.2.1
  have hlat_j := hex.choose_spec.choose_spec.2.2.2.2
  let τ₁ := yOrbTauμ U.G 𝔫 c₀
  have hη₀ : genericComplexPt eSpec ≫ u₀ = X₁.ηU τ₁ := orbToAbelian₀_genericPt U o
  have hη_j : genericComplexPt eSpec ≫ u_j = X₂.ηU (γ_j • τ₁) := by
    rw [orbitGenericComplexPt_eq U c₀, yOrbAbelianPtμ_comp_orbToAbelian, ← hsmul_j]
  let e_ext := crossOrbitHodgeIsoAux (hr3 := U.G.hr3 c₀) (U.G.hpad c₀)
    (U.G.isUnit_card_base c₀) (U.G.isUnit_card_base c_j)
    X₁ X₂ eSpec u₀ u_j τ₁ hγ_j h𝔞_j hN_j hlat_j hη₀ hη_j
  let e_match : (globalHodgeLine W A₀ g).obj ≅ (orbitω₀ U o).obj :=
    eqToIso (by
      dsimp only [orbitω₀, OrbitHodgeLinInput.ω₀, OrbitHodgeLinInput.A₀, OrbitHodgeLinInput.g])
  exact e_pb ≪≫ (ObjectProperty.ι _).mapIso e_ext ≪≫ e_match

end OrbitHodgeLinInst

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
