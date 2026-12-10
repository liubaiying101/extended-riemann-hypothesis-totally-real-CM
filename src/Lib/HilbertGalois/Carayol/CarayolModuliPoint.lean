module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily

/-!
# Carayol moduli points `CarayolModuliPoint` & Kuga–Sato fibre power structures

Defines the PEL-free Carayol complex moduli points `(z, g, P) ∈ ℍ × Dˣ(𝔸^f) × (V_ℂ)^ν` and their
right adelic translation action, together with `CarayolUniversalCurve` (packaging a smooth proper
charted `CarayolGoodReductionDatum`, its `CarayolThetaFamily`, dense complex points, and Kuga–Sato
fibre powers `∏ᶜ (Fin ν → A)` over `Spec R`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ModuliPoints

variable {F : Type} [Field F] [NumberField F]

/-- Complex Carayol Kuga–Sato moduli point at infinite level with `ν` marked tangent vectors:
a pair `(z, g) ∈ ℍ × Dˣ(𝔸^f)` together with `ν` points in `carayolTangentSpace F`. -/
structure CarayolModuliPoint (F : Type) [Field F] [NumberField F] (D : QuatAlg F) (ν : ℕ) where
  z : UpperHalfPlane
  g : D.QuatAdelic
  marked : Fin ν → carayolTangentSpace F

/-- Right adelic translation of a `CarayolModuliPoint` by `h : D.QuatAdelic`. -/
def CarayolModuliPoint.act {D : QuatAlg F} {ν : ℕ}
    (a : CarayolModuliPoint F D ν) (h : D.QuatAdelic) : CarayolModuliPoint F D ν where
  z := a.z
  g := a.g * h
  marked := a.marked

/-- Right adelic translation paired with linear endomorphisms `M i` on the `ν` marked vectors. -/
def CarayolModuliPoint.actMarked {D : QuatAlg F} {ν : ℕ}
    (a : CarayolModuliPoint F D ν) (h : D.QuatAdelic)
    (M : Fin ν → carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F) : CarayolModuliPoint F D ν where
  z := a.z
  g := a.g * h
  marked := fun i ↦ M i (a.marked i)

@[simp]
theorem CarayolModuliPoint.act_one {D : QuatAlg F} {ν : ℕ}
    (a : CarayolModuliPoint F D ν) : a.act 1 = a := by
  cases a
  simp [CarayolModuliPoint.act]

@[simp]
theorem CarayolModuliPoint.act_mul {D : QuatAlg F} {ν : ℕ}
    (a : CarayolModuliPoint F D ν) (h₁ h₂ : D.QuatAdelic) :
    (a.act h₁).act h₂ = a.act (h₁ * h₂) := by
  cases a
  simp [CarayolModuliPoint.act, mul_assoc]

/-- The `κ`-fold fibre power `∏ᶜ (κ → A)` of `X.total` over the base `S` of a `CarayolThetaFamily`. -/
abbrev CarayolThetaFamily.fibrePower [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ) (κ : Type) [Finite.{1} κ] : Over S :=
  Limits.piObj fun _ : κ ↦ X.total

/-- The `i`-th projection from `X.fibrePower κ` to `X.total` on underlying schemes. -/
abbrev CarayolThetaFamily.fibreProj [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ) {κ : Type} [Finite.{1} κ] (i : κ) :
    (X.fibrePower κ).left ⟶ X.total.left :=
  (Limits.Pi.π (fun _ : κ ↦ X.total) i).left

/-- Point of `X.fibrePower κ` attached to a `CarayolThetaObject y` and `κ` sections `Q i`. -/
def CarayolThetaObject.pointOf [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ} {T : Scheme}
    (y : CarayolThetaObject X T) {κ : Type} [Finite.{1} κ]
    (Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)) : T ⟶ (X.fibrePower κ).left :=
  (Limits.Pi.lift fun i ↦ y.isGroupBaseChange.pointEquiv (Q i)).left

@[reassoc (attr := simp)]
theorem CarayolThetaObject.pointOf_hom [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ} {T : Scheme}
    (y : CarayolThetaObject X T) {κ : Type} [Finite.{1} κ]
    (Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)) :
    y.pointOf Q ≫ (X.fibrePower κ).hom = y := by
  simp [CarayolThetaObject.pointOf]

@[reassoc (attr := simp)]
theorem CarayolThetaObject.pointOf_proj [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ} {T : Scheme}
    (y : CarayolThetaObject X T) {κ : Type} [Finite.{1} κ]
    (Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)) (i : κ) :
    y.pointOf Q ≫ X.fibreProj i = (Q i).left ≫ y.toFamily.left :=
  congrArg Over.Hom.left (Limits.Pi.lift_comp_π (fun i ↦ y.isGroupBaseChange.pointEquiv (Q i)) i)

/-- Bundled concrete smooth proper Carayol Shimura curve `M_{D, E_d} → Spec R` equipped with its
`CarayolThetaFamily` and dense complex points indexed by `UpperHalfPlane × D.QuatAdelic`. -/
structure CarayolUniversalCurve [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (D : QuatAlg F) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d))
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Algebra R ℂ] where
  H : Type
  [addCommGroupH : AddCommGroup H]
  [finiteH : Finite H]
  Lg : AddSubgroup H
  Lev : Type
  [addCommGroupLev : AddCommGroup Lev]
  [moduleLev : Module (𝓞 (cmCompositum F d)) Lev]
  inclH : H →+ Lev
  datum : CarayolGoodReductionDatum F (cmCompositum F d) R
  family : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH datum.base.left
    (datum.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R))
  total_eq : family.total = datum.univAb
  obj : UpperHalfPlane × D.QuatAdelic → (New.specOver R ℂ ⟶ datum.base)
  dense : New.IsDenseFamily fun p : UpperHalfPlane × D.QuatAdelic ↦ (obj p).left

attribute [instance] CarayolUniversalCurve.addCommGroupH CarayolUniversalCurve.finiteH
  CarayolUniversalCurve.addCommGroupLev CarayolUniversalCurve.moduleLev

end ModuliPoints

end Lib.HilbertGalois.Carayol
