module

public import Lib.HilbertModularForms.Geometry.Engine.GAGASheetBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelMuNCover
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherGAGAComponent

/-!
# Tower GAGA Bridge (`RMGeometricTowerInput.gaga`)

Proves the `gaga` field of `RMGeometricTowerInput p F P` for `2 ≤ Module.finrank ℚ F` from:
1. Analytic Koecher (`RMKoecherPrinciple`), upgrading holomorphic `Gamma P 𝔫 c`-invariant Čech
   evaluations directly into `ModularForms (k : ℤ) (K1 𝔫)`;
2. Component-wise `ComponentGAGAData` (`RMKoecherGAGAComponent` / `GAGASheetBridge.exists_lagrangeSturmGAGA_equiv`)
   + `classicalLevelOneEquivPrincipalInvariants` + `modularFormsEquivClassicalComponents`,
   establishing surjectivity onto `ModularForms (k : ℤ) (K1 𝔫)`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Concrete geometric & analytic GAGA input at level `𝔫` and weight `k` needed to construct the
`RMGeometricTowerInput.gaga` isomorphism for `2 ≤ Module.finrank ℚ F`. -/
structure RMTowerComponentGAGAInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (lvl : (𝔫 : (Ideal (𝓞 F))⁰) → RMLevelCover p (NarrowRayClassGroup 𝔫))
    (cuspChart : (𝔫 : (Ideal (𝓞 F))⁰) → NarrowClassGroup F → (lvl 𝔫).base.I)
    (evChart : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (c : NarrowClassGroup F) →
      ((lvl 𝔫).base.baseDatum k).M (cuspChart 𝔫 c) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p])
    (evConst : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (O : Type) → [CommRing O] → [IsDomain O] →
      [IsDiscreteValuationRing O] → [Algebra ℤ_[p] O] → [Module.Finite ℤ_[p] O] → (ζ : O) →
      IsPrimitiveRoot ζ (cuspRootOrder p 𝔫) →
      ((i : ((lvl 𝔫).cechDatum k).I) → O ⊗[ℤ_[p]] ((lvl 𝔫).cechDatum k).M i) →ₗ[O]
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ] : Type 2 where
  /-- Componentwise complex-analytic evaluation of algebraic Čech sections on `ℍ^F`. -/
  anComp : cechSections ((lvl 𝔫).cechDatum k) ℂ →ₗ[ℂ]
    (NarrowClassGroup F → HilbertHalfSpace F → ℂ)
  anComp_holo : ∀ y c, IsHolomorphic (anComp y c)
  anComp_gamma : ∀ y c, ∀ γ ∈ Gamma P 𝔫 c, slash (k : ℤ) γ (anComp y c) = anComp y c
  anComp_injective : Function.Injective anComp
  /-- Componentwise principal congruence levels `𝔪_c ≤ 𝔫` carrying Lagrange–Sturm `ComponentGAGAData`. -/
  𝔪 : NarrowClassGroup F → (Ideal (𝓞 F))⁰
  hmn : ∀ c, (𝔪 c).1 ≤ 𝔫.1
  compGAGA : ∀ c : NarrowClassGroup F, ComponentGAGAData F P (k : ℤ) (𝔪 c) c
  /-- Algebraic lift of `Gamma P 𝔫 c`-invariant component sections into `cechSections ((lvl 𝔫).cechDatum k) ℂ`. -/
  liftComp :
    (∀ c : NarrowClassGroup F,
      {s : (compGAGA c).AlgSections //
        ∀ γ ∈ Gamma P 𝔫 c, slash (k : ℤ) γ ((compGAGA c).an s).1 = ((compGAGA c).an s).1}) →
    cechSections ((lvl 𝔫).cechDatum k) ℂ
  anComp_liftComp : ∀ s c, anComp (liftComp s) c = ((compGAGA c).an (s c).1).1
  /-- Local `q`-expansion, diamond, and constant-term compatibilities. -/
  hqExp : ∀ y,
    qExp P (k : ℤ) (ofComponents P (k : ℤ) 𝔫 (anComp y)) =
      cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) ℂ y
  hdiamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) y,
    diamond 𝔫 𝔞 (ofComponents P (k : ℤ) 𝔫 (anComp y)) =
      ofComponents P (k : ℤ) 𝔫
        (anComp ((lvl 𝔫).diamondOp k ℂ (rayClassMk (narrowRayModulus 𝔫) 𝔞) y))
  hconst_ker : ∀ y,
    cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ y = 0 →
      constTermMap P p (k : ℤ) 𝔫 (ofComponents P (k : ℤ) 𝔫 (anComp y)) = 0
  hconst_eq :
    algebraMap O ℂ ζ = Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)) →
    ∀ y g,
      constTermMap P p (k : ℤ) 𝔫 (ofComponents P (k : ℤ) 𝔫 (anComp y)) g =
        cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ y g

/-- Upgrade `RMTowerComponentGAGAInput.anComp` into a `ℂ`-linear map into
`ModularForms (k : ℤ) (K1 𝔫)` using Koecher's principle for `2 ≤ [F : ℚ]` and
`ofComponents_mem_ModularForms`. -/
def anLinearOfTowerComponentInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF : 2 ≤ Module.finrank ℚ F) {P : PolarizationData F}
    {lvl : (𝔫 : (Ideal (𝓞 F))⁰) → RMLevelCover p (NarrowRayClassGroup 𝔫)}
    {cuspChart : (𝔫 : (Ideal (𝓞 F))⁰) → NarrowClassGroup F → (lvl 𝔫).base.I}
    {evChart : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (c : NarrowClassGroup F) →
      ((lvl 𝔫).base.baseDatum k).M (cuspChart 𝔫 c) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p]}
    {evConst : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (O : Type) → [CommRing O] → [IsDomain O] →
      [IsDiscreteValuationRing O] → [Algebra ℤ_[p] O] → [Module.Finite ℤ_[p] O] → (ζ : O) →
      IsPrimitiveRoot ζ (cuspRootOrder p 𝔫) →
      ((i : ((lvl 𝔫).cechDatum k).I) → O ⊗[ℤ_[p]] ((lvl 𝔫).cechDatum k).M i) →ₗ[O]
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O}
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ]
    (G : RMTowerComponentGAGAInput P lvl cuspChart evChart evConst k 𝔫 O ζ hζ) :
    cechSections ((lvl 𝔫).cechDatum k) ℂ →ₗ[ℂ] ModularForms (F := F) (k : ℤ) (K1 𝔫) where
  toFun y :=
    ⟨ofComponents P (k : ℤ) 𝔫 (G.anComp y),
      ofComponents_mem_ModularForms P (G.anComp_gamma y) (G.anComp_holo y)
        fun c ↦ koecher_isBigO_slash_of_Gamma hF P (G.anComp_holo y c) (G.anComp_gamma y c)⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    ext z g
    simp [ofComponents, map_add, slash]
    ring
  map_smul' a y := by
    apply Subtype.ext
    ext z g
    simp [ofComponents, map_smul, slash]
    ring

@[simp]
theorem anLinearOfTowerComponentInput_coe {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F}
    {lvl : (𝔫 : (Ideal (𝓞 F))⁰) → RMLevelCover p (NarrowRayClassGroup 𝔫)}
    {cuspChart : (𝔫 : (Ideal (𝓞 F))⁰) → NarrowClassGroup F → (lvl 𝔫).base.I}
    {evChart : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (c : NarrowClassGroup F) →
      ((lvl 𝔫).base.baseDatum k).M (cuspChart 𝔫 c) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p]}
    {evConst : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (O : Type) → [CommRing O] → [IsDomain O] →
      [IsDiscreteValuationRing O] → [Algebra ℤ_[p] O] → [Module.Finite ℤ_[p] O] → (ζ : O) →
      IsPrimitiveRoot ζ (cuspRootOrder p 𝔫) →
      ((i : ((lvl 𝔫).cechDatum k).I) → O ⊗[ℤ_[p]] ((lvl 𝔫).cechDatum k).M i) →ₗ[O]
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O}
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ]
    (G : RMTowerComponentGAGAInput P lvl cuspChart evChart evConst k 𝔫 O ζ hζ)
    (y : cechSections ((lvl 𝔫).cechDatum k) ℂ) :
    (anLinearOfTowerComponentInput hF G y).1 = ofComponents P (k : ℤ) 𝔫 (G.anComp y) := rfl

/-- **`S9` GAGA Discharge Theorem (pointwise in `k, 𝔫, O, ζ`):** for `2 ≤ Module.finrank ℚ F`,
`RMTowerComponentGAGAInput` yields the full `RMGeometricTowerInput.gaga` equivalence and
compatibilities. -/
theorem rmGeometricTowerInput_gaga_of_componentInput {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F}
    {lvl : (𝔫 : (Ideal (𝓞 F))⁰) → RMLevelCover p (NarrowRayClassGroup 𝔫)}
    {cuspChart : (𝔫 : (Ideal (𝓞 F))⁰) → NarrowClassGroup F → (lvl 𝔫).base.I}
    {evChart : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (c : NarrowClassGroup F) →
      ((lvl 𝔫).base.baseDatum k).M (cuspChart 𝔫 c) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p]}
    {evConst : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (O : Type) → [CommRing O] → [IsDomain O] →
      [IsDiscreteValuationRing O] → [Algebra ℤ_[p] O] → [Module.Finite ℤ_[p] O] → (ζ : O) →
      IsPrimitiveRoot ζ (cuspRootOrder p 𝔫) →
      ((i : ((lvl 𝔫).cechDatum k).I) → O ⊗[ℤ_[p]] ((lvl 𝔫).cechDatum k).M i) →ₗ[O]
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O}
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ]
    (Gk : RMTowerComponentGAGAInput P lvl cuspChart evChart evConst k 𝔫 O ζ hζ) :
    ∃ an : cechSections ((lvl 𝔫).cechDatum k) ℂ ≃ₗ[ℂ] ModularForms (F := F) (k : ℤ) (K1 𝔫),
      (∀ y, qExp P (k : ℤ) (an y).1 =
        cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) ℂ y) ∧
      (∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) y,
        diamond 𝔫 𝔞 (an y).1 =
          (an ((lvl 𝔫).diamondOp k ℂ (rayClassMk (narrowRayModulus 𝔫) 𝔞) y)).1) ∧
      (∀ y, cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ y = 0 →
        constTermMap P p (k : ℤ) 𝔫 (an y).1 = 0) ∧
      (algebraMap O ℂ ζ = Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)) →
        ∀ y g, constTermMap P p (k : ℤ) 𝔫 (an y).1 g =
          cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ y g) := by
  let anLin := anLinearOfTowerComponentInput hF Gk
  have hinj : Function.Injective anLin := fun y₁ y₂ hy ↦ by
    apply Gk.anComp_injective
    ext c z
    have hcomp := congrArg (fun f : ModularForms (F := F) (k : ℤ) (K1 𝔫) ↦
      component P c f.1 z) hy
    have hc (y) : component P c (anLin y).1 z = Gk.anComp y c z :=
      congr_fun (component_ofComponents P (fun c' _ hγ ↦ Gk.anComp_gamma y c' _ hγ) c) z
    simpa [hc] using hcomp
  have hsurj : Function.Surjective anLin := fun f ↦ by
    let φc := modularFormsEquivClassicalComponents P (k : ℤ) 𝔫 f
    choose eqv heqv using fun c : NarrowClassGroup F ↦
      exists_lagrangeSturmGAGA_equiv (Gk.compGAGA c)
    let inv (c : NarrowClassGroup F) :=
      classicalLevelOneEquivPrincipalInvariants P (k : ℤ) (Gk.hmn c) c (φc c)
    let s : ∀ c : NarrowClassGroup F,
        {x : (Gk.compGAGA c).AlgSections //
          ∀ γ ∈ Gamma P 𝔫 c,
            slash (k : ℤ) γ ((Gk.compGAGA c).an x).1 = ((Gk.compGAGA c).an x).1} := fun c ↦
      ⟨(eqv c).symm (inv c).1, fun γ hγ ↦ by
        have han : ((Gk.compGAGA c).an ((eqv c).symm (inv c).1)).1 = (inv c).1.1 := by
          rw [← heqv c, (eqv c).apply_symm_apply]
        rw [han]
        exact (inv c).2 γ hγ⟩
    refine ⟨Gk.liftComp s, Subtype.ext ?_⟩
    apply component_injective P (k : ℤ) 𝔫 (anLin (Gk.liftComp s)).2 f.2
    ext c z
    have hc1 : component P c (anLin (Gk.liftComp s)).1 =
        Gk.anComp (Gk.liftComp s) c :=
      component_ofComponents P (fun c' _ hγ ↦ Gk.anComp_gamma (Gk.liftComp s) c' _ hγ) c
    have hc2 : Gk.anComp (Gk.liftComp s) c = (inv c).1.1 := by
      rw [Gk.anComp_liftComp s c, ← heqv c, (eqv c).apply_symm_apply]
    dsimp only
    rw [hc1, hc2]
    rfl
  refine ⟨LinearEquiv.ofBijective anLin ⟨hinj, hsurj⟩, ?_, ?_, ?_, ?_⟩
  · exact Gk.hqExp
  · exact Gk.hdiamond
  · exact Gk.hconst_ker
  · exact Gk.hconst_eq

/-- Complex `cechQExp` injectivity deduced from `RMTowerComponentGAGAInput` and analytic `qExp_injOn`. -/
theorem cechQExp_complex_injective_of_gaga {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F}
    {lvl : (𝔫 : (Ideal (𝓞 F))⁰) → RMLevelCover p (NarrowRayClassGroup 𝔫)}
    {cuspChart : (𝔫 : (Ideal (𝓞 F))⁰) → NarrowClassGroup F → (lvl 𝔫).base.I}
    {evChart : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (c : NarrowClassGroup F) →
      ((lvl 𝔫).base.baseDatum k).M (cuspChart 𝔫 c) →ₗ[ℤ_[p]] FormalQSeries F (P.t c) ℤ_[p]}
    {evConst : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (O : Type) → [CommRing O] → [IsDomain O] →
      [IsDiscreteValuationRing O] → [Algebra ℤ_[p] O] → [Module.Finite ℤ_[p] O] → (ζ : O) →
      IsPrimitiveRoot ζ (cuspRootOrder p 𝔫) →
      ((i : ((lvl 𝔫).cechDatum k).I) → O ⊗[ℤ_[p]] ((lvl 𝔫).cechDatum k).M i) →ₗ[O]
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O}
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    [Algebra ℤ_[p] ℂ] [Algebra O ℂ] [IsScalarTower ℤ_[p] O ℂ]
    (G : RMTowerComponentGAGAInput P lvl cuspChart evChart evConst k 𝔫 O ζ hζ) :
    Function.Injective
      (cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) ℂ) := by
  let anLin := anLinearOfTowerComponentInput hF G
  intro y₁ y₂ hy
  have hq : qExp P (k : ℤ) (anLin y₁).1 = qExp P (k : ℤ) (anLin y₂).1 := by
    rw [anLinearOfTowerComponentInput_coe, anLinearOfTowerComponentInput_coe,
      G.hqExp, G.hqExp, hy]
  have hf : (anLin y₁).1 = (anLin y₂).1 :=
    qExp_injOn P (k : ℤ) 𝔫 (anLin y₁).2 (anLin y₂).2 hq
  apply G.anComp_injective
  ext c z
  have hc (y) : component P c (anLin y).1 z = G.anComp y c z :=
    congr_fun (component_ofComponents P (fun c' _ hγ ↦ G.anComp_gamma y c' _ hγ) c) z
  rw [← hc y₁, ← hc y₂, hf]

end Lib.HilbertModularForms.Geometry.Engine
