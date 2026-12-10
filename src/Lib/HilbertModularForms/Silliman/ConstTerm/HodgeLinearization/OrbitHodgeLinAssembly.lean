module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinInst
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.Unconditional
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI

/-!
# Unconditional `TrueCoverHodgeLinInput` & All-`p` `TrueCoverHodgeThetaPackage`

Glues per-orbit `(orbitω₀, orbitLin₀)` across the disjoint open cover `yTrueSubOpenμ` of
`(yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).toScheme` via `DisjointFiberLinData`, exporting:
1. `trueCoverGluedHodgeSheaf` (`ω_glob`) and `trueCoverGluedHodgeLin` (`lin_glob`);
2. **`trueCoverHodgeLinInput_trueSetup`**: unconditional `TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫`
   for ALL primes `p` (including `p = 2`) and all totally real fields `F` with `2 ≤ [F : ℚ]`;
3. **`trueCoverHodgeThetaPackage_unconditional`**: unconditional all-`p` (including `p = 2`)
   `TrueCoverHodgeThetaPackage` sealing `(ω_glob, lin_glob, Q, m, eℒ, heℒ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section TrueCoverHodgeLinInst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Glued Hodge invertible sheaf `ω_glob` on `(yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).toScheme`. -/
def trueCoverGluedHodgeSheaf (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    InvertibleSheaf (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).toScheme :=
  let U := mkTrueSetup P p 𝔫
  mkTrueCoverGluedHodgeSheaf (yTrueSubOpenμ U.G 𝔫)
    (pairwise_disjoint_yTrueSubOpenμ U.G 𝔫) (iSup_yTrueSubOpenμ U.G 𝔫)
    (fun o ↦ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme)
    (yTrueSubOpenIsoμ U.G 𝔫) (orbitω₀ U)

def trueCoverActQ (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫 →* Equiv.Perm (OrbitQ 𝔫) where
  toFun g := MulAction.toPerm ((g.1 o).1.2)
  map_one' := by ext q; exact one_smul (NarrowRayClassGroup 𝔫) q
  map_mul' g₁ g₂ := by ext q; exact mul_smul ((g₁.1 o).1.2) ((g₂.1 o).1.2) q

lemma yTrueActElem_one_eq (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 1 o q = 1 := by
  dsimp only [yTrueActElem]
  change orbitCosetAlignElem (mkTrueSetup P p 𝔫).G 𝔫 o ((1 : NarrowRayClassGroup 𝔫) • q) *
      (1 : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)) *
      (orbitCosetAlignElem (mkTrueSetup P p 𝔫).G 𝔫 o q)⁻¹ = 1
  rw [one_smul, mul_one, mul_inv_cancel]

lemma yTrueActElem_mul_eq (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a b : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 (a * b) o q =
      yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 a o ((b.1 o).1.2 • q) *
        yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 b o q := by
  dsimp only [yTrueActElem]
  change orbitCosetAlignElem (mkTrueSetup P p 𝔫).G 𝔫 o (((a.1 o).1.2 * (b.1 o).1.2) • q) *
      ((a.1 o).1.1 ((b.1 o).1.2 • q) * (b.1 o).1.1 q) *
      (orbitCosetAlignElem (mkTrueSetup P p 𝔫).G 𝔫 o q)⁻¹ = _
  rw [mul_smul]
  group

/-- Glued `TrueCoverGroup`-linearization `lin_glob` of `trueCoverGluedHodgeSheaf`. -/
def trueCoverGluedHodgeLin (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    SheafLinearization
      (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
        (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫))
      (trueCoverGluedHodgeSheaf P p 𝔫).obj :=
  let U := mkTrueSetup P p 𝔫
  let σ_glob := restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)
  let W := yTrueSubOpenμ U.G 𝔫
  let U₀ : OrbitIndex 𝔫 → Scheme.{0} := fun o ↦
    (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme
  let f : ∀ idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫, (W idx).toScheme ⟶ U₀ idx.1 :=
    fun idx ↦ (yTrueSubOpenIsoμ U.G 𝔫 idx).hom
  let ℳ₀ : ∀ o : OrbitIndex 𝔫, (U₀ o).Modules := fun o ↦ (orbitω₀ U o).obj
  let B : OrbitIndex 𝔫 → Type := fun o ↦ OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o)
  let σ₀ : ∀ o : OrbitIndex 𝔫, B o →* Aut (U₀ o) := fun o ↦
    yOrbAbelianActμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  let L₀ : ∀ o : OrbitIndex 𝔫, SheafLinearization (σ₀ o) (ℳ₀ o) := orbitLin₀ U
  let actQ := trueCoverActQ P p 𝔫
  let φ (g : TrueCoverGroup U.G 𝔫) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      (W idx).toScheme ⟶ (W ⟨idx.1, actQ idx.1 g idx.2⟩).toScheme :=
    (yTrueSubOpenIsoμ U.G 𝔫 idx).hom ≫
      (σ₀ idx.1 (yTrueActElem U.G 𝔫 g idx.1 idx.2)).asIso.hom ≫
      (yTrueSubOpenIsoμ U.G 𝔫 ⟨idx.1, actQ idx.1 g idx.2⟩).inv
  have hφ (g : TrueCoverGroup U.G 𝔫) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      φ g idx ≫ (W ⟨idx.1, actQ idx.1 g idx.2⟩).ι = (W idx).ι ≫ (σ_glob g).asIso.hom := by
    rw [← cancel_mono (yTrueAbelianOpenμ U.G 𝔫).ι]
    let idx' : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫 := ⟨idx.1, actQ idx.1 g idx.2⟩
    have hrU := restrictAction_hom_ι (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫) g
    have hr0 := restrictAction_hom_ι (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 idx.1))
      (isInvariant_yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 idx.1)) (yTrueActElem U.G 𝔫 g idx.1 idx.2)
    have hact := yTrueιμ_act U.G 𝔫 g idx.1 idx.2
    have hc1 := yTrueSubOpenIsoμ_hom_comp U.G 𝔫 idx
    have hc2 : (yTrueSubOpenIsoμ U.G 𝔫 idx').hom ≫
        (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 idx.1)).ι ≫
        yTrueιμ U.G 𝔫 idx.1 (actQ idx.1 g idx.2) =
        (yTrueSubOpenμ U.G 𝔫 idx').ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι :=
      yTrueSubOpenIsoμ_hom_comp U.G 𝔫 idx'
    dsimp only [φ, σ₀, yOrbAbelianActμ, σ_glob, W]
    simp only [Category.assoc]
    rw [hrU, ← hc2, Iso.inv_hom_id_assoc]
    rw [show ((actQ idx.1) g) idx.2 = (g.1 idx.1).1.2 • idx.2 from rfl]
    rw [← Category.assoc ((restrictAction _ _ _).asIso.hom), hr0, Category.assoc, ← hact,
      ← Category.assoc, ← Category.assoc, Category.assoc (yTrueSubOpenIsoμ U.G 𝔫 idx).hom, hc1]
    rfl
  let γ (g : TrueCoverGroup U.G 𝔫) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : B idx.1 :=
    (yTrueActElem U.G 𝔫 g⁻¹ idx.1 idx.2)⁻¹
  have hγ_one (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : γ 1 idx = 1 := by
    dsimp only [γ]; rw [inv_one, yTrueActElem_one_eq, inv_one]
  have hγ_mul (g₁ g₂ : TrueCoverGroup U.G 𝔫) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      γ (g₁ * g₂) idx = γ g₁ idx * γ g₂ ⟨idx.1, actQ idx.1 g₁⁻¹ idx.2⟩ := by
    dsimp only [γ, actQ]
    rw [mul_inv_rev, yTrueActElem_mul_eq, mul_inv_rev]; rfl
  have hcomm (g : TrueCoverGroup U.G 𝔫) (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) :
      φ g⁻¹ idx ≫ f ⟨idx.1, actQ idx.1 g⁻¹ idx.2⟩ =
        f idx ≫ (σ₀ idx.1 (γ g idx)⁻¹).asIso.hom := by
    dsimp only [φ, f, γ]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, inv_inv]
  ({ actQ := actQ
     φ := φ
     hφ := hφ
     γ := γ
     hγ_one := hγ_one
     hγ_mul := hγ_mul
     hcomm := hcomm } :
    DisjointFiberLinData σ_glob W U₀ f ℳ₀ B σ₀ L₀).toSheafLinearization

/-- **Unconditional `TrueCoverHodgeLinInput` on `mkTrueSetup P p 𝔫`** for ALL primes `p`
(including `p = 2`) and all totally real fields `F`. -/
def trueCoverHodgeLinInput_trueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) :
    TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫 :=
  let U := mkTrueSetup P p 𝔫
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  TrueCoverHodgeLinInput.ofYOrb U.G 𝔫
    (trueCoverGluedHodgeSheaf P p 𝔫)
    (trueCoverGluedHodgeLin P p 𝔫)
    (orbToAug U.G 𝔫)
    (orbToAug_toNull U.G 𝔫)
    fun o q j ↦ ⟨mkTrueCoverGluedFactorHodgeIsoExplicit
      (yTrueSubOpenμ U.G 𝔫) (pairwise_disjoint_yTrueSubOpenμ U.G 𝔫) (iSup_yTrueSubOpenμ U.G 𝔫)
      (fun o' ↦ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
      (yTrueSubOpenIsoμ U.G 𝔫) (orbitω₀ U) o q (orbToAug U.G 𝔫 o j)
      (augMinCompactHodgeOpen (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        (U.G.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        (U.G.hA3 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))
      (orbitFactorHodgeIso P p 𝔫 o j)⟩

/-- `factorToAugOpen` on `trueCoverHodgeLinInput_trueSetup` equals
`(yTrueSubOpenIsoμ ...).hom ≫ orbToAug ...`. -/
theorem trueCoverHodgeLinInput_trueSetup_factorToAugOpen
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsNoetherianRing (mkTrueSetup P p 𝔫).G.OGlob :=
      (mkTrueSetup P p 𝔫).G.isNoetherianRing_OGlob
    (trueCoverHodgeLinInput_trueSetup P p 𝔫).factorToAugOpen o q j =
      (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).hom ≫
        orbToAug (mkTrueSetup P p 𝔫).G 𝔫 o j := rfl

/-- Composing `factorToAugOpen` on `trueCoverHodgeLinInput_trueSetup` with
`finiteToAbelianOfRmMinCompactAug` recovers `(yTrueSubOpenIsoμ ...).hom ≫ orbToAbelian ...`. -/
theorem trueCoverHodgeLinInput_trueSetup_factorToAugOpen_comp_finiteToAbelian
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    (trueCoverHodgeLinInput_trueSetup P p 𝔫).factorToAugOpen o q j ≫
        finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j) =
      (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom ≫ orbToAbelian U.G 𝔫 o j := by
  let U := mkTrueSetup P p 𝔫
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  exact Category.assoc _ _ _

/-- **Unconditional all-`p` (including `p = 2`) `TrueCoverHodgeThetaPackage`** sealing
`(ω_glob, lin_glob, Q, m, eℒ, heℒ)` on `levelCoverTrue` over `O_unr`. -/
def trueCoverHodgeThetaPackage_unconditional (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) :=
  mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫)

end TrueCoverHodgeLinInst

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
