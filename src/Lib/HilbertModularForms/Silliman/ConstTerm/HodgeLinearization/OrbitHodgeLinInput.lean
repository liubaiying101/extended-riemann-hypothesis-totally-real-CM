module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.EtaleDiamondLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericField
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeExtensionSpec
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalCocycle
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointUnique
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalCocycleOne
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SchemeDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Mathlib.Tactic.Lemma

/-!
# Orbit Hodge Linearization Input and Generic Fiber Helpers

Provides `OrbitHodgeLinInput` on any integral normal locally Noetherian scheme `W` along with
generic-point tools:
1. `genericFiberSpecKIso`: identifies `pullback C.toOver.hom (genericPt W)` over `Spec (.of K)`
   with `(C.baseChange (eSpec.inv ≫ genericPt W)).toScheme`.
2. `isIso_of_baseChange_complex_iso`: faithfully flat descent of isomorphisms over `Spec (.of K)`
   along `specAlgMap K ℂ`.
3. `exists_twistedGenericPt_of_aut`: any automorphism `f : W ≅ W` twists `genericComplexPt eSpec`
   into another embedding `alg' : Algebra K ℂ` with `specAlgMap alg' ≫ eSpec.inv ≫ genericPt W =
   genericComplexPt eSpec ≫ f.hom`.
4. `OrbitHodgeLinInput` and derived abelian-scheme / ideal-quotient / unit-invariance helpers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section GenericFiberHelpers

def genericFiberSpecKIsoAux {W : Scheme.{0}} [IsIntegral W] {K : Type} [Field K]
    (eSpec : Spec W.functionField ≅ Spec (.of K)) (C : AbelianScheme W) :
    pullback C.toOver.hom (genericPt W) ≅
      pullback C.toOver.hom (eSpec.inv ≫ genericPt W) where
  hom := pullback.lift (pullback.fst C.toOver.hom (genericPt W))
    (pullback.snd C.toOver.hom (genericPt W) ≫ eSpec.hom) <| by
      rw [Category.assoc, Iso.hom_inv_id_assoc]; exact pullback.condition
  inv := pullback.lift (pullback.fst C.toOver.hom (eSpec.inv ≫ genericPt W))
    (pullback.snd C.toOver.hom (eSpec.inv ≫ genericPt W) ≫ eSpec.inv) <| by
      rw [Category.assoc]; exact pullback.condition
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- Canonical isomorphism `pullback C.toOver.hom (genericPt W) ≅ (C.baseChange (eSpec.inv ≫ genericPt W)).toScheme`
over `Spec (.of K)`. -/
def genericFiberSpecKIso {W : Scheme.{0}} [IsIntegral W] {K : Type} [Field K]
    (eSpec : Spec W.functionField ≅ Spec (.of K)) (C : AbelianScheme W) :
    pullback C.toOver.hom (genericPt W) ≅
      (C.baseChange (eSpec.inv ≫ genericPt W)).toScheme :=
  genericFiberSpecKIsoAux eSpec C

@[reassoc (attr := simp)]
lemma genericFiberSpecKIso_hom_bcFst {W : Scheme.{0}} [IsIntegral W] {K : Type} [Field K]
    (eSpec : Spec W.functionField ≅ Spec (.of K)) (C : AbelianScheme W) :
    (genericFiberSpecKIso eSpec C).hom ≫ BoundaryFrame.bcFst C (eSpec.inv ≫ genericPt W) =
      pullback.fst C.toOver.hom (genericPt W) :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma genericFiberSpecKIso_hom_bcSnd {W : Scheme.{0}} [IsIntegral W] {K : Type} [Field K]
    (eSpec : Spec W.functionField ≅ Spec (.of K)) (C : AbelianScheme W) :
    (genericFiberSpecKIso eSpec C).hom ≫ BoundaryFrame.bcSnd C (eSpec.inv ≫ genericPt W) =
      genericFiberOver eSpec C :=
  pullback.lift_snd ..

@[reassoc (attr := simp)]
lemma genericFiberSpecKIso_inv_fst {W : Scheme.{0}} [IsIntegral W] {K : Type} [Field K]
    (eSpec : Spec W.functionField ≅ Spec (.of K)) (C : AbelianScheme W) :
    (genericFiberSpecKIso eSpec C).inv ≫ pullback.fst C.toOver.hom (genericPt W) =
      BoundaryFrame.bcFst C (eSpec.inv ≫ genericPt W) :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma genericFiberSpecKIso_inv_snd {W : Scheme.{0}} [IsIntegral W] {K : Type} [Field K]
    (eSpec : Spec W.functionField ≅ Spec (.of K)) (C : AbelianScheme W) :
    (genericFiberSpecKIso eSpec C).inv ≫ pullback.snd C.toOver.hom (genericPt W) =
      BoundaryFrame.bcSnd C (eSpec.inv ≫ genericPt W) ≫ eSpec.inv :=
  pullback.lift_snd ..

/-- If a `Spec (.of K)`-morphism `f : X ⟶ Y` becomes an isomorphism after base change along
`specAlgMap K ℂ`, then `f` is already an isomorphism over `Spec (.of K)`. -/
theorem isIso_of_baseChange_complex_iso {K : Type} [Field K] [Algebra K ℂ]
    {X Y : Scheme.{0}} {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (f : X ⟶ Y) (hf : f ≫ fY = fX)
    (eℂ : pullback fX (specAlgMap K ℂ) ≅ pullback fY (specAlgMap K ℂ))
    (hbc : Descent.baseChangeMap (K := K) (L := ℂ) f hf = eℂ.hom) :
    IsIso f := by
  have heℂ_snd : eℂ.hom ≫ pullback.snd fY (specAlgMap K ℂ) = pullback.snd fX (specAlgMap K ℂ) := by
    rw [← hbc]; exact pullback.lift_snd ..
  have heℂ_aut (σ : ℂ ≃ₐ[K] ℂ) :
      (autAction fX σ).hom ≫ eℂ.hom = eℂ.hom ≫ (autAction fY σ).hom := by
    rw [← hbc]
    apply pullback.hom_ext
    · simp [autAction, Descent.baseChangeMap, Category.assoc]
    · simp [autAction, Descent.baseChangeMap, Category.assoc]
  obtain ⟨eK, heK_over, heK_bc, -⟩ :=
    complex_descend_schemeIso_of_autInvariant (K := K) fX fY eℂ heℂ_snd heℂ_aut
  have hfeq : f = eK.hom := schemeHom_ext_of_baseChange (L := ℂ) hf heK_over (hbc.trans heK_bc.symm)
  rw [hfeq]; infer_instance

/-- Any automorphism `f : W ≅ W` of an integral scheme `W` sends `genericComplexPt eSpec` to a
second `Spec (.of K)`-point `η₂ : Spec (.of ℂ) ⟶ Spec (.of K)` with
`η₂ ≫ eSpec.inv ≫ genericPt W = genericComplexPt eSpec ≫ f.hom`. -/
theorem exists_twistedGenericPt_of_aut {W : Scheme.{0}} [IsIntegral W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (f : W ≅ W) :
    ∃ η₂ : Spec (.of ℂ) ⟶ Spec (.of K),
      η₂ ≫ eSpec.inv ≫ genericPt W = genericComplexPt eSpec ≫ f.hom := by
  have : IsDominant f.hom := ⟨f.hom.homeomorph.surjective.denseRange⟩
  let x₀ : Spec (.of ℂ) := ⟨⊥, inferInstance⟩
  have hpt : (genericComplexPt eSpec ≫ f.hom) x₀ = genericPoint W := by
    change f.hom (genericComplexPt eSpec x₀) = genericPoint W
    rw [genericComplexPt_apply]
    exact Scheme.Hom.genericPoint_eq_of_isDominant f.hom
  have : IsDominant (genericComplexPt eSpec ≫ f.hom) :=
    isDominant_of_apply_eq_genericPoint _ ⟨x₀, hpt⟩
  obtain ⟨ψ, hψ⟩ := exists_functionField_hom_of_dominant_Spec (genericComplexPt eSpec ≫ f.hom)
  refine ⟨Spec.map ψ ≫ eSpec.hom, ?_⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact hψ

end GenericFiberHelpers

section OrbitHodgeLinInputDef

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional abstract input bundle for constructing a `G`-linearization
`SheafLinearization σW (globalHodgeLine W A₀ g).obj` on an integral normal locally Noetherian
scheme `W` equipped with a pullback `u₀ : W ⟶ X.U_ab.toScheme` of a concrete RM family `X`, a
generic complex point `genericComplexPt eSpec`, and a family of integral ideals `𝔞 h` (with
invertible norms on `W`) and `GL₂⁺(F)`-matrices `γ h` satisfying principal-unit-congruence
unit and multiplication decompositions. -/
structure OrbitHodgeLinInput
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r)
    (hpad : RMHasPadding F r 1) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O))
    {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C)
    {W : Scheme.{0}} [IsIntegral W] [IsNormalScheme W] [IsLocallyNoetherian W]
    (u₀ : W ⟶ X.U_ab.toScheme) {G : Type} [Group G] (σW : G →* Aut W)
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K)) : Type 1 where
  τ₁ : HilbertHalfSpace F
  hη₀ : genericComplexPt eSpec ≫ u₀ = X.ηU τ₁
  𝔞 : G → Ideal (𝓞 F)
  h𝔞_ne : ∀ h, 𝔞 h ≠ ⊥
  hN_unit : ∀ h, IsUnit ((Ideal.absNorm (𝔞 h) : ℕ) : Γ(W, ⊤))
  γ : G → GL (Fin 2) F
  hγ_plus : ∀ h, γ h ∈ GL2Plus F
  hlat : ∀ h (v : Fin 2 → F),
    v ∈ polarizationLattice ((P.t c) : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* ((γ h)⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        𝔞 h • polarizationLattice ((P.t c) : FractionalIdeal (𝓞 F)⁰ F)
  hη_act : ∀ h, (genericComplexPt eSpec ≫ (σW h⁻¹).asIso.hom) ≫ u₀ = X.ηU (γ h • τ₁)
  h_one_decomp :
    ∃ (α₁ β₁ : 𝓞 F) (hα₁ : NumberField.IsTotallyPositive (α₁ : F))
      (hβ₁ : NumberField.IsTotallyPositive (β₁ : F)),
      𝔞 1 * Ideal.span {β₁} = Ideal.span {α₁} ∧
      ∃ (γ_c : GL (Fin 2) F), γ_c ∈ rmPrincipalUnitCong P he hn hr i 𝔫 ∧
        γ 1 = Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 ((β₁ : F) / (α₁ : F))
            (div_ne_zero (by exact_mod_cast rm_ne_zero_of_totPos hβ₁)
              (by exact_mod_cast rm_ne_zero_of_totPos hα₁))) * γ_c
  h_mul_decomp : ∀ h₁ h₂ : G,
    ∃ (α β : 𝓞 F) (hα : NumberField.IsTotallyPositive (α : F))
      (hβ : NumberField.IsTotallyPositive (β : F)),
      𝔞 (h₁ * h₂) * Ideal.span {β} = 𝔞 h₁ * 𝔞 h₂ * Ideal.span {α} ∧
      ∃ (γ_c : GL (Fin 2) F), γ_c ∈ rmPrincipalUnitCong P he hn hr i 𝔫 ∧
        γ (h₁ * h₂) = Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 ((β : F) / (α : F))
            (div_ne_zero (by exact_mod_cast rm_ne_zero_of_totPos hβ)
              (by exact_mod_cast rm_ne_zero_of_totPos hα))) * γ_c * (γ h₂ * γ h₁)

namespace OrbitHodgeLinInput

variable {P : PolarizationData F} {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
  {he : IsOddPolChoice (P.t c) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
  [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
  [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O)}
  {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
  {X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C}
  {W : Scheme.{0}} [IsIntegral W] [IsNormalScheme W] [IsLocallyNoetherian W]
  {u₀ : W ⟶ X.U_ab.toScheme} {G : Type} [Group G] {σW : G →* Aut W}
  {K : Type} [Field K] [Algebra K ℂ] {eSpec : Spec W.functionField ≅ Spec (.of K)}

abbrev g (_ : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) : ℕ :=
  Module.finrank ℚ F

abbrev A₀ (_ : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) : AbelianScheme W :=
  (rmAbelianScheme X).baseChange u₀

abbrev rm₀ (_ : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    RMAction F ((rmAbelianScheme X).baseChange u₀) :=
  rmActionBaseChange (rmActionOfConcreteFamily X) u₀

instance instSmoothA₀ (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    SmoothOfRelativeDimension D.g D.A₀.toOver.hom :=
  have : SmoothOfRelativeDimension D.g (rmAbelianScheme X).toOver.hom := X.relDim
  smooth_baseChange (rmAbelianScheme X) D.g u₀

abbrev A_h (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    AbelianScheme W :=
  D.A₀.baseChange (σW h⁻¹).asIso.hom

instance instSmoothAh (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    SmoothOfRelativeDimension D.g (D.A_h h).toOver.hom :=
  smooth_baseChange D.A₀ D.g (σW h⁻¹).asIso.hom

abbrev Q (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :=
  idealQuotient D.g D.A₀ D.rm₀ (rmConcreteFamilyFiberClosedInProjSpace X u₀)
    (D.𝔞 h) (D.h𝔞_ne h) (D.hN_unit h)

abbrev ω₀ (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) : InvertibleSheaf W :=
  globalHodgeLine W D.A₀ D.g

abbrev uUnit (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    Γ(W, ⊤)ˣ :=
  (D.hN_unit h).unit⁻¹

abbrev pK (_ : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    Spec (.of K) ⟶ W :=
  eSpec.inv ≫ genericPt W

abbrev η_W (_ : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    Spec (.of ℂ) ⟶ W :=
  genericComplexPt eSpec

lemma hη_one (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    X.ηU (D.γ 1 • D.τ₁) = X.ηU D.τ₁ := by
  obtain ⟨α₁, β₁, hα₁, hβ₁, -, γ_c, hγc, hγ₁_eq⟩ := D.h_one_decomp
  rw [hγ₁_eq, gl2_mul_smul, scalar_gl2_smul]
  exact (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P he hn hr hr3 hpad i 𝔫 hT X hγc D.τ₁).1

lemma hη_mul (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h₁ h₂ : G) :
    X.ηU (D.γ (h₁ * h₂) • D.τ₁) = X.ηU (D.γ h₂ • (D.γ h₁ • D.τ₁)) := by
  obtain ⟨α, β, hα, hβ, -, γ_c, hγc, hγ₁₂_eq⟩ := D.h_mul_decomp h₁ h₂
  have hτ : D.γ (h₁ * h₂) • D.τ₁ = γ_c • (D.γ h₂ • (D.γ h₁ • D.τ₁)) := by
    rw [hγ₁₂_eq, mul_assoc, gl2_mul_smul, gl2_mul_smul, scalar_gl2_smul, gl2_mul_smul]
  rw [hτ]
  exact (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P he hn hr hr3 hpad i 𝔫 hT X hγc
    (D.γ h₂ • (D.γ h₁ • D.τ₁))).1

lemma hη_act_mul (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h₁ h₂ : G) :
    ((D.η_W ≫ (σW h₁⁻¹).asIso.hom) ≫ (σW h₂⁻¹).asIso.hom) ≫ u₀ =
      X.ηU (D.γ h₂ • (D.γ h₁ • D.τ₁)) := by
  rw [Category.assoc D.η_W, ← aut_inv_mul_hom σW h₁ h₂, D.hη_act (h₁ * h₂), D.hη_mul h₁ h₂]

lemma huUnit_inv (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h₁ h₂ : G) :
    (σW h₁⁻¹).asIso.hom.appTop (D.uUnit h₂ : Γ(W, ⊤)) = (D.uUnit h₂ : Γ(W, ⊤)) := by
  let u₀_w := (D.hN_unit h₂).unit
  have hmul := congrArg ((σW h₁⁻¹).asIso.hom.appTop.hom) u₀_w.mul_inv
  rw [map_mul, map_one, show (u₀_w : Γ(W, ⊤)) = (Ideal.absNorm (D.𝔞 h₂) : ℕ) from IsUnit.unit_spec _,
    map_natCast] at hmul
  calc (σW h₁⁻¹).asIso.hom.appTop.hom (u₀_w⁻¹).1
      = (u₀_w⁻¹).1 * (((Ideal.absNorm (D.𝔞 h₂) : ℕ) : Γ(W, ⊤)) *
          (σW h₁⁻¹).asIso.hom.appTop.hom (u₀_w⁻¹).1) := by
        rw [← mul_assoc, ← show (u₀_w : Γ(W, ⊤)) = _ from IsUnit.unit_spec _,
          u₀_w.inv_mul, one_mul]
    _ = (u₀_w⁻¹).1 := by rw [hmul, mul_one]

end OrbitHodgeLinInput

end OrbitHodgeLinInputDef

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
