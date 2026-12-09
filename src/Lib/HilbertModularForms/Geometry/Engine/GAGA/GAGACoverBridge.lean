module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.AllCuspNormConst
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherGAGAComponent
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelMuNGAGABridge
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Complex GAGA, Koecher Principle, and All-Cusps `normConstTerm` Bridge

Proves `RouteCppGAGAPkg` for `2 ≤ [F : ℚ]`:
1. `RouteCppComponentGAGAInput` & `routeCppGAGAPkg_of_componentInput`: upgrades any `ℂ`-vector
   space `AlgSections` with injective holomorphic `Gamma P 𝔫 c`-invariant component evaluation,
   componentwise `ComponentGAGAData`, algebraic lift, and `qExp`/`diamond`/`normConstTerm`/`constTermMap`
   compatibilities into `RouteCppGAGAPkg P p k 𝔫 AlgSections` via Koecher (`RMKoecherPrinciple`) and
   Lagrange–Sturm GAGA (`GAGASheetBridge`).
2. `routeCppGAGAPkg_of_towerComponentInput`: bridges `RMTowerComponentGAGAInput` into
   `RouteCppGAGAPkg P p (k : ℤ) 𝔫 (cechSections ((lvl 𝔫).cechDatum k) ℂ)`.
3. `RouteCppGAGAPkg.cuspSubmodule` & `RouteCppGAGAPkg.cuspEquiv`: all-cusps `CuspForms k (K1 𝔫)`
   comparison (`∀ 𝒜 : CuspRep F, G.algNormConst 𝒜 s = 0 ↔ G.equiv s ∈ CuspForms k (K1 𝔫)`), plus
   `C_pkSpace` / `C_pkChar` / `diamondCusp` / `qExp` compatibilities from `AllCuspNormConst`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section ComponentGAGAHub

/-- Componentwise GAGA + Koecher + all-cusp normalization input at level `K₁(𝔫)` and weight `k`
for an arbitrary `ℂ`-vector space `AlgSections`. -/
structure RouteCppComponentGAGAInput (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (AlgSections : Type*) [AddCommGroup AlgSections]
    [Module ℂ AlgSections] : Type _ where
  anComp : AlgSections →ₗ[ℂ] (NarrowClassGroup F → HilbertHalfSpace F → ℂ)
  anComp_holo : ∀ s c, IsHolomorphic (anComp s c)
  anComp_gamma : ∀ s c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (anComp s c) = anComp s c
  anComp_injective : Function.Injective anComp
  𝔪 : NarrowClassGroup F → (Ideal (𝓞 F))⁰
  hmn : ∀ c, (𝔪 c).1 ≤ 𝔫.1
  compGAGA : ∀ c : NarrowClassGroup F, ComponentGAGAData F P k (𝔪 c) c
  liftComp :
    (∀ c : NarrowClassGroup F,
      {x : (compGAGA c).AlgSections //
        ∀ γ ∈ Gamma P 𝔫 c, slash k γ ((compGAGA c).an x).1 = ((compGAGA c).an x).1}) →
    AlgSections
  anComp_liftComp : ∀ x c, anComp (liftComp x) c = ((compGAGA c).an (x c).1).1
  algQExp : AlgSections →ₗ[ℂ] QExpansion F ℂ
  hqExp : ∀ s, qExp P k (ofComponents P k 𝔫 (anComp s)) = algQExp s
  algDiamond : idealsPrimeTo (narrowRayModulus 𝔫) → AlgSections →ₗ[ℂ] AlgSections
  hdiamond : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) s,
    diamond 𝔫 𝔞 (ofComponents P k 𝔫 (anComp s)) =
      ofComponents P k 𝔫 (anComp (algDiamond 𝔞 s))
  algNormConst : CuspRep F → AlgSections →ₗ[ℂ] ℂ
  hnormConst : ∀ s (𝒜 : CuspRep F),
    normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp s)) 𝒜 = algNormConst 𝒜 s
  algConstMap : AlgSections →ₗ[ℂ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ)
  hconstMap : ∀ s, constTermMap P p k 𝔫 (ofComponents P k 𝔫 (anComp s)) = algConstMap s

/-- **Unconditional Koecher + Lagrange–Sturm GAGA Hub Constructor (`2 ≤ [F : ℚ]`):**
upgrades `RouteCppComponentGAGAInput` into `RouteCppGAGAPkg P p k 𝔫 AlgSections`. -/
def routeCppGAGAPkg_of_componentInput (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (I : RouteCppComponentGAGAInput P p k 𝔫 AlgSections) :
    RouteCppGAGAPkg P p k 𝔫 AlgSections :=
  let anLin : AlgSections →ₗ[ℂ] ModularForms (F := F) k (K1 𝔫) :=
    { toFun := fun s ↦
        ⟨ofComponents P k 𝔫 (I.anComp s),
          ofComponents_mem_ModularForms P (I.anComp_gamma s) (I.anComp_holo s)
            fun c ↦ koecher_isBigO_slash_of_Gamma hF P (I.anComp_holo s c) (I.anComp_gamma s c)⟩
      map_add' := fun s₁ s₂ ↦ Subtype.ext <| by ext z g; simp [ofComponents, map_add, slash]; ring
      map_smul' := fun a s ↦ Subtype.ext <| by ext z g; simp [ofComponents, map_smul, slash]; ring }
  have hinj : Function.Injective anLin := fun s₁ s₂ hs ↦ by
    apply I.anComp_injective
    ext c z
    have hcomp := congrArg (fun f : ModularForms (F := F) k (K1 𝔫) ↦ component P c f.1 z) hs
    have hc (s) : component P c (anLin s).1 z = I.anComp s c z :=
      congr_fun (component_ofComponents P (fun c' _ hγ ↦ I.anComp_gamma s c' _ hγ) c) z
    simpa [hc] using hcomp
  have hsurj : Function.Surjective anLin := fun f ↦ by
    let φc := modularFormsEquivClassicalComponents P k 𝔫 f
    choose eqv heqv using fun c : NarrowClassGroup F ↦
      exists_lagrangeSturmGAGA_equiv (I.compGAGA c)
    let inv (c : NarrowClassGroup F) :=
      classicalLevelOneEquivPrincipalInvariants P k (I.hmn c) c (φc c)
    let x : ∀ c : NarrowClassGroup F,
        {u : (I.compGAGA c).AlgSections //
          ∀ γ ∈ Gamma P 𝔫 c, slash k γ ((I.compGAGA c).an u).1 = ((I.compGAGA c).an u).1} :=
      fun c ↦ ⟨(eqv c).symm (inv c).1, fun γ hγ ↦ by
        have han : ((I.compGAGA c).an ((eqv c).symm (inv c).1)).1 = (inv c).1.1 := by
          rw [← heqv c, (eqv c).apply_symm_apply]
        rw [han]; exact (inv c).2 γ hγ⟩
    refine ⟨I.liftComp x, Subtype.ext ?_⟩
    apply component_injective P k 𝔫 (anLin (I.liftComp x)).2 f.2
    ext c z
    have hc1 : component P c (anLin (I.liftComp x)).1 = I.anComp (I.liftComp x) c :=
      component_ofComponents P (fun c' _ hγ ↦ I.anComp_gamma (I.liftComp x) c' _ hγ) c
    have hc2 : I.anComp (I.liftComp x) c = (inv c).1.1 := by
      rw [I.anComp_liftComp x c, ← heqv c, (eqv c).apply_symm_apply]
    dsimp only; rw [hc1, hc2]; rfl
  { equiv := LinearEquiv.ofBijective anLin ⟨hinj, hsurj⟩
    algQExp := I.algQExp
    equiv_qExp := I.hqExp
    algDiamond := I.algDiamond
    equiv_diamond := I.hdiamond
    algNormConst := I.algNormConst
    equiv_normConst := I.hnormConst
    algConstMap := I.algConstMap
    equiv_constMap := I.hconstMap }

/-- Bridges `RMLevelMuNGAGABridge.RMTowerComponentGAGAInput` directly into `RouteCppGAGAPkg`
for `2 ≤ [F : ℚ]` (automatically supplying `algNormConst` at ALL cusps `𝒜 : CuspRep F`!). -/
def routeCppGAGAPkg_of_towerComponentInput {p : ℕ} [Fact p.Prime] (hF : 2 ≤ Module.finrank ℚ F)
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
    (hζ_eq : algebraMap O ℂ ζ = Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)))
    (Gk : RMTowerComponentGAGAInput P lvl cuspChart evChart evConst k 𝔫 O ζ hζ) :
    RouteCppGAGAPkg P p (k : ℤ) 𝔫 (cechSections ((lvl 𝔫).cechDatum k) ℂ) :=
  let anLin := anLinearOfTowerComponentInput hF Gk
  let normConstLin (𝒜 : CuspRep F) : cechSections ((lvl 𝔫).cechDatum k) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ normConstTerm P (k : ℤ) 𝔫 (anLin y).1 𝒜
      map_add' := fun y₁ y₂ ↦ by
        rw [map_add, normConstTerm_eq_diffNorm_mul_adelicNormConstTerm,
          normConstTerm_eq_diffNorm_mul_adelicNormConstTerm,
          normConstTerm_eq_diffNorm_mul_adelicNormConstTerm]
        unfold adelicNormConstTerm
        have hraw : rawConstTerm 𝔫 ((anLin y₁).1 + (anLin y₂).1) (cuspRepToGL P 𝒜) =
            rawConstTerm 𝔫 (anLin y₁).1 (cuspRepToGL P 𝒜) +
              rawConstTerm 𝔫 (anLin y₂).1 (cuspRepToGL P 𝒜) :=
          rawConstTerm_eq_of_tendsto ((ModularForms (k : ℤ) (K1 𝔫)).add_mem (anLin y₁).2 (anLin y₂).2)
            ((tendsto_rawConstTerm (anLin y₁).2 _).add (tendsto_rawConstTerm (anLin y₂).2 _))
        change _ * (_ * rawConstTerm 𝔫 ((anLin y₁).1 + (anLin y₂).1) _) = _
        rw [hraw]; ring
      map_smul' := fun c y ↦ by
        rw [map_smul, normConstTerm_eq_diffNorm_mul_adelicNormConstTerm,
          normConstTerm_eq_diffNorm_mul_adelicNormConstTerm]
        unfold adelicNormConstTerm
        have hraw : rawConstTerm 𝔫 (c • (anLin y).1) (cuspRepToGL P 𝒜) =
            c * rawConstTerm 𝔫 (anLin y).1 (cuspRepToGL P 𝒜) :=
          rawConstTerm_eq_of_tendsto ((ModularForms (k : ℤ) (K1 𝔫)).smul_mem c (anLin y).2)
            ((tendsto_rawConstTerm (anLin y).2 _).const_mul c)
        change _ * (_ * rawConstTerm 𝔫 (c • (anLin y).1) _) = c * _
        rw [hraw]; ring }
  let qExpLin : cechSections ((lvl 𝔫).cechDatum k) ℂ →ₗ[ℂ] QExpansion F ℂ :=
    { toFun := cechQExp P ((lvl 𝔫).cechDatum k) (cechEvalOfChart P _ (cuspChart 𝔫) (evChart k 𝔫)) ℂ
      map_add' := map_add _
      map_smul' := fun c y ↦ by
        rw [← Gk.hqExp (c • y), ← Gk.hqExp y, RingHom.id_apply,
          show ofComponents P (k : ℤ) 𝔫 (Gk.anComp (c • y)) = c • (anLin y).1 from
            congrArg Subtype.val (anLin.map_smul c y)]
        exact (qExpLinear P (k : ℤ)).map_smul c ⟨(anLin y).1, (anLin y).2.1.2⟩ }
  let diaLin (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
      cechSections ((lvl 𝔫).cechDatum k) ℂ →ₗ[ℂ] cechSections ((lvl 𝔫).cechDatum k) ℂ :=
    { toFun := (lvl 𝔫).diamondOp k ℂ (rayClassMk (narrowRayModulus 𝔫) 𝔞)
      map_add' := map_add _
      map_smul' := fun c y ↦ by
        apply Gk.anComp_injective
        ext cl z
        have hc (x) : component P cl (ofComponents P (k : ℤ) 𝔫 (Gk.anComp x)) z = Gk.anComp x cl z :=
          congr_fun (component_ofComponents P (fun c' _ hγ ↦ Gk.anComp_gamma x c' _ hγ) cl) z
        rw [← hc, ← Gk.hdiamond 𝔞 (c • y), show ofComponents P (k : ℤ) 𝔫 (Gk.anComp (c • y)) =
            c • ofComponents P (k : ℤ) 𝔫 (Gk.anComp y) from congrArg Subtype.val (anLin.map_smul c y),
          show diamond 𝔫 𝔞 (c • ofComponents P (k : ℤ) 𝔫 (Gk.anComp y)) =
            c • diamond 𝔫 𝔞 (ofComponents P (k : ℤ) 𝔫 (Gk.anComp y)) from rfl,
          Gk.hdiamond 𝔞 y]
        simpa [Pi.smul_apply, component, map_smul, hc] using Or.inl (hc _) }
  let constLin : cechSections ((lvl 𝔫).cechDatum k) ℂ →ₗ[ℂ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) :=
    { toFun := cechConst O ((lvl 𝔫).cechDatum k) (evConst k 𝔫 O ζ hζ) ℂ
      map_add' := map_add _
      map_smul' := fun c y ↦ by
        ext g; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Gk.hconst_eq hζ_eq (c • y) g, ← Gk.hconst_eq hζ_eq y g,
          show ofComponents P (k : ℤ) 𝔫 (Gk.anComp (c • y)) = c • (anLin y).1 from
            congrArg Subtype.val (anLin.map_smul c y)]
        simp only [constTermMap]; split_ifs
        · change normConstTermAdelic P (k : ℤ) 𝔫 (c • (anLin y).1) g =
              c * normConstTermAdelic P (k : ℤ) 𝔫 (anLin y).1 g
          rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P ((ModularForms (k : ℤ) (K1 𝔫)).smul_mem c (anLin y).2),
            normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P (anLin y).2]
          unfold adelicNormConstTerm
          have hraw : rawConstTerm 𝔫 (c • (anLin y).1) g = c * rawConstTerm 𝔫 (anLin y).1 g :=
            rawConstTerm_eq_of_tendsto ((ModularForms (k : ℤ) (K1 𝔫)).smul_mem c (anLin y).2)
              ((tendsto_rawConstTerm (anLin y).2 g).const_mul c)
          rw [hraw]; ring
        · simp }
  routeCppGAGAPkg_of_componentInput hF
    { anComp := Gk.anComp
      anComp_holo := Gk.anComp_holo
      anComp_gamma := Gk.anComp_gamma
      anComp_injective := Gk.anComp_injective
      𝔪 := Gk.𝔪
      hmn := Gk.hmn
      compGAGA := Gk.compGAGA
      liftComp := Gk.liftComp
      anComp_liftComp := Gk.anComp_liftComp
      algQExp := qExpLin
      hqExp := Gk.hqExp
      algDiamond := diaLin
      hdiamond := Gk.hdiamond
      algNormConst := normConstLin
      hnormConst := fun _ _ ↦ rfl
      algConstMap := constLin
      hconstMap := fun y ↦ funext fun g ↦ Gk.hconst_eq hζ_eq y g }

end ComponentGAGAHub

section CuspAndCyclotomicBridges

/-- Algebraic cusp-form submodule of `AlgSections`: sections vanishing under `G.algNormConst 𝒜`
at **all** cusps `𝒜 : CuspRep F`. -/
def RouteCppGAGAPkg.cuspSubmodule {P : PolarizationData F} {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) : Submodule ℂ AlgSections :=
  ⨅ 𝒜 : CuspRep F, LinearMap.ker (G.algNormConst 𝒜)

/-- **All-cusps `CuspForms` equivalence from `RouteCppGAGAPkg` + `AllCuspNormConstPkg`:**
`G.cuspSubmodule ≃ₗ[ℂ] CuspForms k (K1 𝔫)`. -/
def RouteCppGAGAPkg.cuspEquiv {P : PolarizationData F} {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) :
    G.cuspSubmodule ≃ₗ[ℂ] CuspForms (F := F) k (K1 𝔫) where
  toFun s := ⟨(G.equiv s.1).1,
    ((allCuspNormConstPkg P p k 𝔫).mem_cuspForms_iff_forall_normConstTerm (G.equiv s.1).2).mpr
      fun 𝒜 ↦ by
        rw [G.equiv_normConst s.1 𝒜]
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp s.2 𝒜)⟩
  invFun f := ⟨G.equiv.symm ⟨f.1, f.2.1⟩, by
    rw [RouteCppGAGAPkg.cuspSubmodule, Submodule.mem_iInf]
    intro 𝒜
    rw [LinearMap.mem_ker, ← G.equiv_normConst, G.equiv.apply_symm_apply]
    exact ((allCuspNormConstPkg P p k 𝔫).mem_cuspForms_iff_forall_normConstTerm f.2.1).mp f.2 𝒜⟩
  map_add' s₁ s₂ := Subtype.ext <| by
    change (G.equiv (s₁.1 + s₂.1)).1 = (G.equiv s₁.1).1 + (G.equiv s₂.1).1
    rw [G.equiv.map_add]; rfl
  map_smul' c s := Subtype.ext <| by
    change (G.equiv (c • s.1)).1 = c • (G.equiv s.1).1
    rw [G.equiv.map_smul]; rfl
  left_inv s := Subtype.ext (G.equiv.symm_apply_apply s.1)
  right_inv f := Subtype.ext <| by
    change (G.equiv (G.equiv.symm ⟨f.1, f.2.1⟩)).1 = f.1
    rw [G.equiv.apply_symm_apply]

theorem RouteCppGAGAPkg.algConstMap_mem_C_pkSpace {P : PolarizationData F} {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) (s : AlgSections) :
    G.algConstMap s ∈ C_pkSpace p k 𝔫 ℂ := by
  rw [← G.equiv_constMap s]
  exact (allCuspNormConstPkg P p k 𝔫).constTermMap_mem_C_pkSpace (G.equiv s).2

theorem RouteCppGAGAPkg.algConstMap_mem_C_pkChar {P : PolarizationData F} {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {s : AlgSections} (hs : s ∈ G.charSubmodule ψ) :
    G.algConstMap s ∈ C_pkChar p k 𝔫 ℂ ψ := by
  rw [← G.equiv_constMap s]
  exact (allCuspNormConstPkg P p k 𝔫).constTermMap_mem_C_pkChar (G.charEquiv ψ ⟨s, hs⟩).2

theorem RouteCppGAGAPkg.algConstMap_diamond {P : PolarizationData F} {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (s : AlgSections) :
    G.algConstMap (G.algDiamond 𝔞 s) = diamondCusp 𝔫 𝔞 ℂ (G.algConstMap s) := by
  rw [← G.equiv_constMap (G.algDiamond 𝔞 s), ← G.equiv_diamond 𝔞 s, ← G.equiv_constMap s]
  exact (allCuspNormConstPkg P p k 𝔫).constTermMap_diamond 𝔞 (G.equiv s).2

theorem RouteCppGAGAPkg.algConstMap_infty {P : PolarizationData F} {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) (s : AlgSections) (cl : NarrowClassGroup F) :
    G.algConstMap s (componentRep P cl) = (G.algQExp s).const cl := by
  rw [← G.equiv_constMap s, ← G.equiv_qExp s]
  exact (allCuspNormConstPkg P p k 𝔫).constTermMap_infty (G.equiv s).2 cl

theorem RouteCppGAGAPkg.algConstMap_eq_zero_iff {P : PolarizationData F} {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {AlgSections : Type*} [AddCommGroup AlgSections] [Module ℂ AlgSections]
    (G : RouteCppGAGAPkg P p k 𝔫 AlgSections) (s : AlgSections) :
    G.algConstMap s = 0 ↔
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → G.algNormConst 𝒜 s = 0 := by
  rw [← G.equiv_constMap s, (allCuspNormConstPkg P p k 𝔫).constTermMap_eq_zero_iff (G.equiv s).2]
  simp_rw [G.equiv_normConst s]

end CuspAndCyclotomicBridges

end Lib.HilbertModularForms.Geometry.Engine.GAGA
