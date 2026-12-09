module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugArc
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspFiberFiniteness
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torus
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Unipotent
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.AlgebraicGeometry.Neron.Model
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Lib.HilbertModularForms.Geometry.Engine.RMConnectedAbelian
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# Reduction-Type Interfaces for `RMBadReductionCusp`

Defines:
- `strictHenselizationDVR` and its `IsDomain` / `IsDiscreteValuationRing` instances;
- `RMGenericArc` and derived helpers (`valArc`, `genPoint`, `abelianScheme`, `abelianVariety`,
  `rmEnd`);
- the reduction-type predicates `RMArcGoodReduction` and `RMArcPurelyToric`;
- the reduction-property interfaces `I_Dich`, `I_D5`, `I_GR`, `I_GA` and their augmented counterparts;
- the predicates `NeronExistsSh`, `ChevalleyLite`, and `MulByDegree`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField CategoryTheory.Obj

namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 1. Strict henselization helper for DVRs -/

/-- Strict henselization of a universe-`0` discrete valuation ring, pointed in the algebraic
closure of its residue field. -/
noncomputable def strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] : CommAlgCat.{0} V :=
  letI : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
    Algebra.compHom (AlgebraicClosure (IsLocalRing.ResidueField V))
      (algebraMap V (IsLocalRing.ResidueField V))
  TauCeti.StrictHenselization.algebra V (AlgebraicClosure (IsLocalRing.ResidueField V))

private lemma isLocalHom_toAlgebraicClosureResidueField (V : Type) [CommRing V] [IsLocalRing V] :
    letI : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
      Algebra.compHom (AlgebraicClosure (IsLocalRing.ResidueField V))
        (algebraMap V (IsLocalRing.ResidueField V))
    IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) := by
  let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
    Algebra.compHom (AlgebraicClosure (IsLocalRing.ResidueField V))
      (algebraMap V (IsLocalRing.ResidueField V))
  refine ⟨fun a ha ↦ ?_⟩
  by_contra hnu
  exact ha.ne_zero (by
    change algebraMap (IsLocalRing.ResidueField V) _ (IsLocalRing.residue V a) = 0
    rw [(IsLocalRing.residue_eq_zero_iff a).mpr ((IsLocalRing.mem_maximalIdeal a).mpr hnu),
      map_zero])

instance isDomain_strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] : IsDomain (strictHenselizationDVR V) := by
  let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
    Algebra.compHom (AlgebraicClosure (IsLocalRing.ResidueField V))
      (algebraMap V (IsLocalRing.ResidueField V))
  have : IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) :=
    isLocalHom_toAlgebraicClosureResidueField V
  change IsDomain (TauCeti.StrictHenselization.algebra V
    (AlgebraicClosure (IsLocalRing.ResidueField V)))
  infer_instance

instance isDiscreteValuationRing_strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] : IsDiscreteValuationRing (strictHenselizationDVR V) := by
  let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
    Algebra.compHom (AlgebraicClosure (IsLocalRing.ResidueField V))
      (algebraMap V (IsLocalRing.ResidueField V))
  have : IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) :=
    isLocalHom_toAlgebraicClosureResidueField V
  exact TauCeti.StrictHenselization.isDiscreteValuationRing_algebra V
    (AlgebraicClosure (IsLocalRing.ResidueField V))

/-! ### 2. `RMGenericArc` and derived helpers -/

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A complete DVR arc into `C.scheme.left` centred at `z₀` whose generic point lifts to the
generic complex point `(C.point X.τ₀).left` compatibly with a complex valuation `v`. -/
structure RMGenericArc
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (z₀ : C.scheme.left) : Type 1 where
  V : Type
  [cr : CommRing V]
  [dom : IsDomain V]
  [dvr : IsDiscreteValuationRing V]
  [fin : Finite (IsLocalRing.ResidueField V)]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  E : Type
  [fld : Field E]
  [alg : Algebra V E]
  [frac : IsFractionRing V E]
  [char0 : CharZero E]
  arc : Spec (CommRingCat.of V) ⟶ C.scheme.left
  arc_closed : arc (IsLocalRing.closedPoint V) = z₀
  ι : E →+* ℂ
  v : Valuation ℂ NNReal
  ψ : V →+* v.valuationSubring
  ψ_eq : ∀ a, (ψ a : ℂ) = ι (algebraMap V E a)
  ψ_local : IsLocalHom ψ
  compat :
    Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ arc =
    (C.point X.τ₀).left

attribute [instance] RMGenericArc.cr RMGenericArc.dom RMGenericArc.dvr RMGenericArc.fin
  RMGenericArc.complete RMGenericArc.fld RMGenericArc.alg RMGenericArc.frac RMGenericArc.char0

section Helpers

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
  {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The valuation-ring arc induced by `γ` along `γ.ψ : γ.V →+* γ.v.valuationSubring`. -/
def RMGenericArc.valArc {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) :
    Spec (CommRingCat.of γ.v.valuationSubring) ⟶ C.scheme.left :=
  Spec.map (CommRingCat.ofHom γ.ψ) ≫ γ.arc

/-- The closed point of `γ.valArc` maps to `z₀`. -/
lemma RMGenericArc.valArc_closed {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) :
    γ.valArc (IsLocalRing.closedPoint γ.v.valuationSubring) = z₀ := by
  have : IsLocalHom γ.ψ := γ.ψ_local
  have hcp : Spec.map (CommRingCat.ofHom γ.ψ) (IsLocalRing.closedPoint γ.v.valuationSubring) =
      IsLocalRing.closedPoint γ.V :=
    PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap γ.ψ)
  change γ.arc (Spec.map (CommRingCat.ofHom γ.ψ) (IsLocalRing.closedPoint γ.v.valuationSubring)) = z₀
  rw [hcp, γ.arc_closed]

/-- The generic point of `γ.valArc` recovers `(C.point X.τ₀).left`. -/
lemma RMGenericArc.specMap_comp_valArc {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {z₀ : C.scheme.left} (γ : RMGenericArc X z₀) :
    specMap γ.v.valuationSubring.subtype ≫ γ.valArc = (C.point X.τ₀).left := by
  have hcomp : γ.v.valuationSubring.subtype.comp γ.ψ = γ.ι.comp (algebraMap γ.V γ.E) := by
    ext a
    exact γ.ψ_eq a
  rw [valArc, specMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact γ.compat

/-- The generic point of `γ` lifted into the open abelian locus `X.U_ab`. -/
def RMGenericArc.genPoint {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) :
    Spec (CommRingCat.of γ.E) ⟶ X.U_ab.toScheme :=
  IsOpenImmersion.lift X.U_ab.ι
    (Spec.map (CommRingCat.ofHom (algebraMap γ.V γ.E)) ≫ γ.arc) <| by
    rintro _ ⟨x, rfl⟩
    let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
    have hx : x = Spec.map (CommRingCat.ofHom γ.ι) pt := Subsingleton.elim _ _
    rw [hx, ← Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom γ.ι)) _ pt, γ.compat,
      ← X.ηU_eq X.τ₀, Scheme.Hom.comp_apply]
    exact ⟨X.ηU X.τ₀ pt, rfl⟩

/-- `γ.genPoint` composes with `X.U_ab.ι` to the generic point of `γ.arc`. -/
@[reassoc (attr := simp)]
lemma RMGenericArc.genPoint_comp_ι {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {z₀ : C.scheme.left} (γ : RMGenericArc X z₀) :
    γ.genPoint ≫ X.U_ab.ι = Spec.map (CommRingCat.ofHom (algebraMap γ.V γ.E)) ≫ γ.arc :=
  IsOpenImmersion.lift_fac X.U_ab.ι _ _

/-- The universal abelian family `X.A_U` packaged as a TauCeti `AbelianScheme` over `X.U_ab`. -/
def RMConcreteFamily.abelianScheme (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    TauCeti.AlgebraicGeometry.AbelianScheme X.U_ab.toScheme where
  toOver := X.A_U
  grpObj :=
    { one := AddMonObj.zero (X := X.A_U)
      mul := AddMonObj.add (X := X.A_U)
      inv := AddGrpObj.neg (X := X.A_U)
      one_mul := AddMonObj.zero_add (X := X.A_U)
      mul_one := AddMonObj.add_zero (X := X.A_U)
      mul_assoc := AddMonObj.add_assoc (X := X.A_U)
      left_inv := AddGrpObj.left_neg (X := X.A_U)
      right_inv := AddGrpObj.right_neg (X := X.A_U) }
  isProper := X.embeds.isProper
  smooth := X.isAbelian.toSmooth
  geometricallyConnected := geometricallyConnected_of_isAbelianScheme

/-- The generic fibre of `X.abelianScheme` along `γ.genPoint`, as an abelian variety over `γ.E`. -/
def RMGenericArc.abelianVariety {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) :
    TauCeti.AlgebraicGeometry.AbelianVariety γ.E :=
  (X.abelianScheme.baseChange γ.genPoint).toAbelianVariety

/-- The real-multiplication endomorphism `d ∈ 𝓞_F` on the generic fibre `γ.abelianVariety`. -/
def RMGenericArc.rmEnd {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) (d : 𝓞 F) :
    γ.abelianVariety.toOver ⟶ γ.abelianVariety.toOver :=
  (Over.pullback γ.genPoint).map (d • 𝟙 X.A_U)

/-! ### 3. Reduction-type predicates and pillar interfaces -/

/-- `γ` has good reduction after a finite étale local DVR extension `V'` of `γ.V`. -/
def RMArcGoodReduction {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) : Prop :=
  ∃ (V' : Type) (_ : CommRing V') (_ : IsDomain V') (_ : IsDiscreteValuationRing V')
    (_ : Finite (IsLocalRing.ResidueField V')) (_ : Algebra γ.V V') (_ : Module.Finite γ.V V')
    (_ : Algebra.Etale γ.V V') (_ : IsLocalHom (algebraMap γ.V V'))
    (E' : Type) (_ : Field E') (_ : Algebra V' E') (_ : IsFractionRing V' E')
    (_ : Algebra γ.E E') (_ : Algebra γ.V E')
    (_ : IsScalarTower γ.V V' E') (_ : IsScalarTower γ.V γ.E E')
    (𝒜 : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (CommRingCat.of V'))),
    Nonempty (𝒜.baseChange (Spec.algebraMap V' E') ≅
      TauCeti.AlgebraicGeometry.AbelianScheme.ofAbelianVariety (γ.abelianVariety.baseChange E'))

/-- `γ` has purely toric (split-torus identity component) Néron reduction with compatible
`𝓞_F`-action after a finite étale local DVR extension `V'` of `γ.V`. -/
def RMArcPurelyToric {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left}
    (γ : RMGenericArc X z₀) : Prop :=
  ∃ (V' : Type) (_ : CommRing V') (_ : IsDomain V') (_ : IsDiscreteValuationRing V')
    (_ : Finite (IsLocalRing.ResidueField V')) (_ : Algebra γ.V V') (_ : Module.Finite γ.V V')
    (_ : Algebra.Etale γ.V V') (_ : IsLocalHom (algebraMap γ.V V'))
    (E' : Type) (_ : Field E') (_ : Algebra V' E') (_ : IsFractionRing V' E')
    (_ : Algebra γ.E E') (_ : Algebra γ.V E')
    (_ : IsScalarTower γ.V V' E') (_ : IsScalarTower γ.V γ.E E')
    (𝒜 : Over (Spec (CommRingCat.of V'))) (_ : GrpObj 𝒜)
    (_ : Smooth 𝒜.hom) (_ : IsSeparated 𝒜.hom) (_ : QuasiCompact 𝒜.hom)
    (e : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (γ.abelianVariety.baseChange E').toOver)
    (_ : IsMonHom e.hom)
    (act : 𝓞 F → (𝒜 ⟶ 𝒜)),
    TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty
      (Spec.algebraMap (strictHenselizationDVR V') (FractionRing (strictHenselizationDVR V')))
      ((Over.pullback (Spec.algebraMap V' (strictHenselizationDVR V'))).obj 𝒜) ∧
    (∀ d, IsMonHom (act d)) ∧
    act 1 = 𝟙 𝒜 ∧
    (∀ a b, act (a * b) = act a ≫ act b) ∧
    (∀ a b, act (a + b) = lift (act a) (act b) ≫ MonObj.mul) ∧
    (∀ d, (Over.pullback (Spec.algebraMap V' E')).map (act d) ≫
        e.hom ≫ eqToHom (γ.abelianVariety.baseChange_toOver E') =
      e.hom ≫ eqToHom (γ.abelianVariety.baseChange_toOver E') ≫
        (Over.pullback (Spec.algebraMap γ.E E')).map (γ.rmEnd d)) ∧
    (∃ j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V')
        (Fin (Module.finrank ℚ F))).X ⟶
        (Over.pullback (Spec.algebraMap V' (IsLocalRing.ResidueField V'))).obj 𝒜,
      IsOpenImmersion j.left ∧ IsMonHom j)

/-- Dichotomy pillar interface: every generic arc has either good or purely toric reduction. -/
def I_Dich (X : RMConcreteFamily P he hn hr hr1 i ιO C) : Prop :=
  ∀ (z₀ : C.scheme.left) (γ : RMGenericArc X z₀),
    RMArcGoodReduction γ ∨ RMArcPurelyToric γ

/-- `D5` pillar interface: every purely toric generic arc maps into the cusp locus on `C0`. -/
def I_D5 [Fintype (RMLevelIndex P e (r * r * n))]
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (π : C.scheme ⟶ C0.scheme) : Prop :=
  ∀ (z₀ : C.scheme.left) (γ : RMGenericArc X z₀),
    RMArcPurelyToric γ → π.left z₀ ∈ rmCuspLocus C0

/-- Good-reduction pillar interface: abelian-scheme reduction implies theta good reduction. -/
def I_GR (X : RMConcreteFamily P he hn hr hr1 i ιO C) : Prop :=
  ∀ (z₀ : C.scheme.left) (γ : RMGenericArc X z₀),
    RMArcGoodReduction γ →
    HasGoodReduction (L := rmLattice P X.τ₀) (rmAutomorphyForm e (r * r * n) X.τ₀)
      (rmMultiplier e (r * r * n) X.τ₀) γ.v r

/-- Generic-arc existence pillar interface: every closed point outside `X.U_ab` admits an arc. -/
def I_GA (X : RMConcreteFamily P he hn hr hr1 i ιO C) : Prop :=
  ∀ z₀ : C.scheme.left, IsClosed ({z₀} : Set C.scheme.left) → z₀ ∉ X.U_ab →
    Nonempty (RMGenericArc X z₀)

end Helpers

/-! ### 4. General geometric predicates -/

/-- Existence of a Néron model over the strict henselization of a DVR. -/
def NeronExistsSh (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety (FractionRing (strictHenselizationDVR V))) :
    Prop :=
  Nonempty (TauCeti.AlgebraicGeometry.Neron.NeronModel
    (Spec.algebraMap (strictHenselizationDVR V) (FractionRing (strictHenselizationDVR V)))
    A.toOver)

/-- Chevalley structure theorem (commutative smooth connected case over a perfect field). -/
def ChevalleyLite (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom] : Prop :=
  ∃ (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (q : Grp.mk G ⟶ Grp.mk B.toOver)
    (T U : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)),
    Flat q.hom.hom.left ∧
    Surjective q.hom.hom.left ∧
    TauCeti.torusAffineGroupSchemeProperty k T ∧
    TauCeti.smoothUnipotentAffineGroupSchemeProperty k U ∧
    Nonempty (Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X))

/-- Degree and étaleness of multiplication by `m` (prime to `char k`) on an abelian variety. -/
def MulByDegree (k : Type) [Field k] (B : TauCeti.AlgebraicGeometry.AbelianVariety k) : Prop :=
  ∀ m : ℕ, (m : k) ≠ 0 →
    let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (m : ℤ)).hom.hom
    IsFinite f.hom.hom.left ∧ Etale f.hom.hom.left ∧
      ∀ s, TauCeti.GroupScheme.degree f s = m ^ (2 * Module.finrank k B.TangentSpace)

/-! ### 5. Augmented reduction-property interfaces -/

section AugInterfaces

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
  {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Projection of an augmented generic arc along `π₁ : C_aug.scheme ⟶ C.scheme`. -/
def RMGenericArcAug.toBase {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left}
    (γ : RMGenericArcAug X C_aug z₀) :
    RMGenericArc X ((rmAugProj1 C_aug).left z₀) where
  V := γ.V
  E := γ.E
  arc := γ.arc ≫ (rmAugProj1 C_aug).left
  arc_closed := congrArg (rmAugProj1 C_aug).left γ.arc_closed
  ι := γ.ι
  v := γ.v
  ψ := γ.ψ
  ψ_eq := γ.ψ_eq
  ψ_local := γ.ψ_local
  compat := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc (Spec.map (CommRingCat.ofHom γ.ι)),
      γ.compat, ← Over.comp_left, rmAugProj1_comp_point]

/-- Augmented generic-arc existence interface: every closed point outside `π₁⁻¹(X.U_ab)` admits
an augmented arc into `C_aug`. -/
def I_GA_aug (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Prop :=
  ∀ z₀ : C_aug.scheme.left, IsClosed ({z₀} : Set C_aug.scheme.left) →
    z₀ ∉ rmAugOpenAbelianLocus X C_aug → Nonempty (RMGenericArcAug X C_aug z₀)

/-- Augmented `D5` interface: every purely toric augmented arc maps into `rmAugCuspLocus C0`. -/
def I_D5_aug [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Prop :=
  ∀ (z₀ : C_aug.scheme.left) (γ : RMGenericArcAug X C_aug z₀),
    RMArcPurelyToric γ.toBase → (rmAugProjNull C_aug).left z₀ ∈ rmAugCuspLocus C0

/-- Augmented good-reduction interface: abelian-scheme reduction on `γ.toBase` implies theta good
reduction for `γ.v`. -/
def I_GR_aug (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : Prop :=
  ∀ (z₀ : C_aug.scheme.left) (γ : RMGenericArcAug X C_aug z₀),
    RMArcGoodReduction γ.toBase →
    HasGoodReduction (L := rmLattice P X.τ₀) (rmAutomorphyForm e (r * r * n) X.τ₀)
      (rmMultiplier e (r * r * n) X.τ₀) γ.v r

/-- `I_GR X` immediately implies `I_GR_aug X C_aug` by composing along `π₁`. -/
theorem iGR_aug_of_iGR {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    (C_aug : RMAugLevelClosure C C0) (hGR : I_GR X) : I_GR_aug X C_aug :=
  fun z₀ γ hgood ↦ hGR ((rmAugProj1 C_aug).left z₀) γ.toBase hgood

end AugInterfaces

end Lib.HilbertModularForms.Geometry.Engine
