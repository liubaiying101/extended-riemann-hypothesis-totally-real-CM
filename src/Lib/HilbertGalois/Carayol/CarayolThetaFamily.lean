module

public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolUniversalAbelian
public import Lib.Shimura.AbelianScheme.Pairings
public import Lib.Shimura.ThetaGroup
import Mathlib.Tactic.Lemma

/-!
# Carayol `𝒪_B`-theta families and `CarayolThetaObject`

Defines the Carayol `𝒪_B`-theta family and object structures:
* `CarayolClassLaws`: parallelogram law, `β_d`-adjointness, and quadratic formula for `New.Pic`,
* `CarayolThetaFamily`: `4g`-dim `𝒪_B`-abelian scheme `total → S` with `𝓞 E_d`-action, commuting
  `𝒪`-endomorphisms `quatAct`, projective theta embedding `lineBundle`, level points, and local
  `IsThetaStructure`,
* `CarayolThetaObject`, `.groupScheme`, `.toFamily`, `.isGroupBaseChange`, `.lineBundle`,
  `.levelPoints`, and `CarayolHasSpanningCoords`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ThetaFamilyDefs

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Polarization class laws for `c : New.Pic A.left` on a Carayol `𝓞 E_d`-abelian scheme `A → S`. -/
def CarayolClassLaws {d : ℕ} [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {S : Scheme} {A : Over S} [New.AddObj A] [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    (c : New.Pic A.left) : Prop :=
  c.ParallelogramLaw ∧
  ∀ ⦃T : Over S⦄ (x y : T ⟶ A),
    c.pairing ((carayolHalfInt F d) • x) y = c.pairing x ((1 - carayolHalfInt F d) • y) ∧
    c.atPoint y = c.pairing ((carayolHalfInt F d) • y) y + c.atPoint 0

/-- Carayol `𝒪_B`-theta family over an `𝓞 E_d`-scheme `(S, τ)` (PEL-free replacement for
`New.ThetaFamily D S τ`), carrying both `𝓞 E_d`-action and commuting `𝒪`-endomorphisms. -/
structure CarayolThetaFamily {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (H : Type) [AddCommGroup H] [Finite H] (Lg : AddSubgroup H)
    (Lev : Type) [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    (inclH : H →+ Lev) (S : Scheme) (τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))) where
  total : Over S
  [isAbelianScheme : New.IsAbelianScheme total]
  [moduleObj : New.ModuleObj (𝓞 (cmCompositum F d)) total]
  quatAct : 𝒪.carrier → (total ⟶ total)
  quatAct_linear : ∀ q : 𝒪.carrier, New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q)
  quatAct_add : ∀ q₁ q₂ : 𝒪.carrier, quatAct (q₁ + q₂) = quatAct q₁ + quatAct q₂
  quatAct_mul : ∀ q₁ q₂ : 𝒪.carrier, quatAct (q₁ * q₂) = quatAct q₂ ≫ quatAct q₁
  quatAct_one : quatAct 1 = 𝟙 total
  quatAct_int : ∀ a : 𝓞 F,
    quatAct ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • 𝟙 total
  lineBundle : New.LineBundle total.left H
  embeds : lineBundle.IsProjEmbedding total.hom
  levelPoints : Lev →ₗ[𝓞 (cmCompositum F d)] (𝟙_ (Over S) ⟶ total)
  odd_card_H : Odd (Nat.card H)
  theta_law : ∀ {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (CommRingCat.of B) ⟶ S)
    {T : Over (Spec (CommRingCat.of B))} [New.AddObj T] [New.ModuleObj (𝓞 (cmCompositum F d)) T]
    {q : (Over.map t).obj T ⟶ total} (h : New.IsGroupBaseChange t (B := T) q),
    ∃ c : H → AddChar H B,
      New.Variety.IsThetaStructure Lg
        ((h.pullSection ∘ₗ levelPoints).toAddMonoidHom.comp inclH)
        (embeds.isLinearSystem.pull q.left) c
  class_laws : CarayolClassLaws (F := F) (d := d) lineBundle.picClass
  relative_dim : SmoothOfRelativeDimension (carayolAbelianDim F) total.hom
  eq_of_level_coords_eq : ∀ {B : CommRingCat} (t t' : Spec B ⟶ S),
    t ≫ τ = t' ≫ τ →
    (∀ l : Lev, lineBundle.pull (t ≫ (levelPoints l).left) =
      lineBundle.pull (t' ≫ (levelPoints l).left)) →
    t = t'

attribute [instance] CarayolThetaFamily.isAbelianScheme CarayolThetaFamily.moduleObj
  CarayolThetaFamily.relative_dim

/-- An object of a `CarayolThetaFamily` over a scheme `T`: a morphism `T ⟶ S`. -/
abbrev CarayolThetaObject {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (_ : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ) (T : Scheme) : Type :=
  T ⟶ S

namespace CarayolThetaObject

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
  {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
  {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ} {T : Scheme}
  (x : CarayolThetaObject X T)

/-- The pulled-back `𝒪_B`-abelian scheme of `x`. -/
def groupScheme : Over T := Over.pullback x |>.obj X.total
  deriving New.AddObj, New.ModuleObj (𝓞 (cmCompositum F d)), New.IsAbelianScheme

/-- Canonical projection from `x.groupScheme` to `X.total` over `x`. -/
def toFamily : (Over.map x).obj x.groupScheme ⟶ X.total :=
  (Over.mapPullbackAdj x).counit.app X.total

omit [NumberField.IsTotallyReal F] in
/-- `x.toFamily` is a group base change respecting `𝓞 E_d`-action. -/
lemma isGroupBaseChange : New.IsGroupBaseChange x x.toFamily :=
  New.Variety.isGroupBaseChange_counit x

/-- The pulled-back theta line bundle on `x.groupScheme`. -/
def lineBundle : New.LineBundle x.groupScheme.left H :=
  X.lineBundle.pull x.toFamily.left

/-- Pulled-back level points on `x.groupScheme`. -/
def levelPoints : Lev →ₗ[𝓞 (cmCompositum F d)] (𝟙_ (Over T) ⟶ x.groupScheme) :=
  x.isGroupBaseChange.pullSection ∘ₗ X.levelPoints

/-- Canonical base-change map `x₀.groupScheme ⟶ x.groupScheme` along `f : T₀ ⟶ T` with `f ≫ x = x₀`. -/
def pullbackMap {T₀ : Scheme} {x₀ : CarayolThetaObject X T₀} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    (Over.map f).obj x₀.groupScheme ⟶ x.groupScheme :=
  x.isGroupBaseChange.pointEquiv.symm
    (Over.homMk (U := (Over.map x).obj ((Over.map f).obj x₀.groupScheme)) (V := X.total)
      x₀.toFamily.left (by simp [Category.assoc, hf, x₀.toFamily.w]))

end CarayolThetaObject

/-- Rigidity condition (`HasSpanningCoords`) for a `CarayolThetaObject` over a ring `R`. -/
def CarayolHasSpanningCoords {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {R : Type} [CommRing R] (x : CarayolThetaObject X (Spec (CommRingCat.of R))) : Prop :=
  ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (φ : R →+* B),
    let y : CarayolThetaObject X (Spec (CommRingCat.of B)) := New.specMap φ ≫ x
    New.HasConstFunctions y.groupScheme.hom ∧
      Submodule.span B (Set.range (New.Variety.coordSection
        (X.embeds.isLinearSystem.pull y.toFamily.left))) = ⊤

end ThetaFamilyDefs

end Lib.HilbertGalois.Carayol
