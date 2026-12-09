module

public import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
public import Lib.HilbertModularForms.Silliman.ConstTerm.AutCTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.DirectAnalyticBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# `O_unr`-Level Hodge-Frame Analytification Input and Tensor Maps

Defines `S7OLevelAnalyticFrameInput D` (generic on `D : S7OLevelBoundaryData P L Q`), together
with linearity helpers and tensor-lifted `qExpTensorMap`, `anTensorMap`, `bdryEvalTensorMap`,
`uNormOfFrame`, and `qExpSecOfFrame`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section AnalyticHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma ofComponents_zero (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ofComponents P k 𝔫 0 = 0 := by
  funext z g
  exact (congrFun ((slashLinear k (componentDecomp P 𝔫 g).2.1⁻¹).map_zero) z : _)

lemma ofComponents_add (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f₁ f₂ : NarrowClassGroup F → HilbertHalfSpace F → ℂ) :
    ofComponents P k 𝔫 (f₁ + f₂) = ofComponents P k 𝔫 f₁ + ofComponents P k 𝔫 f₂ := by
  funext z g
  exact (congrFun ((slashLinear k (componentDecomp P 𝔫 g).2.1⁻¹).map_add
    (f₁ (componentDecomp P 𝔫 g).1) (f₂ (componentDecomp P 𝔫 g).1)) z : _)

lemma ofComponents_smul (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (a : ℂ) (f : NarrowClassGroup F → HilbertHalfSpace F → ℂ) :
    ofComponents P k 𝔫 (a • f) = a • ofComponents P k 𝔫 f := by
  funext z g
  exact (congrFun ((slashLinear k (componentDecomp P 𝔫 g).2.1⁻¹).map_smul a
    (f (componentDecomp P 𝔫 g).1)) z : _)

lemma constTermMap_zero (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) : constTermMap P p k 𝔫 0 = 0 := by
  funext g; dsimp only [constTermMap]; split_ifs with h
  · rw [normConstTermAdelic, normConstTerm_zero]; rfl
  · rfl

lemma constTermMap_add (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ ModularForms k (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 (f₁ + f₂) = constTermMap P p k 𝔫 f₁ + constTermMap P p k 𝔫 f₂ := by
  funext g; simp [constTermMap, normConstTermAdelic, normConstTerm_add P hf₁ hf₂]; split_ifs <;> simp

lemma constTermMap_smul (P : PolarizationData F) (p : ℕ) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (a : ℂ) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 (a • f) = a • constTermMap P p k 𝔫 f := by
  funext g; simp [constTermMap, normConstTermAdelic, normConstTerm_smul P a hf]

omit [NumberField.IsTotallyReal F] in
lemma qExpMap_smul {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : A) (q : QExpansion F A) : QExpansion.map φ (a • q) = φ a • QExpansion.map φ q := by
  ext <;> simp [QExpansion.map]

omit [NumberField.IsTotallyReal F] in
lemma cpkSpace_mapRingHom_smul {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type*} [CommRing O] [CommRing R'] (f : O →+* R') (a : O) (x : C_pkSpace p k 𝔫 O) :
    C_pkSpace_mapRingHom k f (a • x) = f a • C_pkSpace_mapRingHom k f x := by
  ext g; exact map_mul f a (x.1 g)

end AnalyticHelpers

section OLevelFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Generic `O_unr`-level Hodge-frame analytification input on `D : S7OLevelBoundaryData P L Q`
(parameterized generically on `D`, compatible with any projective quotient cover `L`). -/
structure S7OLevelAnalyticFrameInput {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) : Type 2 where
  htrivO :
    (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial (Spec (.of D.closedBoundary.A_O))
  qExpSecO : ∀ (q : ℕ) (r : Fin D.hodge.m),
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →ₗ[L.E.O'] QExpansion F L.E.O'
  IsCanon : (L.E.O' →+* ℂ) → Prop
  hcanon_aut : ComplexAutExtendProp →
    ∀ φO : L.E.O' →+* ℂ, ∃ τ : ℂ ≃+* ℂ, IsCanon (τ.symm.toRingHom.comp φO)
  anO : ∀ (_hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (φO : L.E.O' →+* ℂ) (_hφO : IsCanon φO) (_q : ℕ) (_r : Fin D.hodge.m),
    Γ((TauCeti.tensorPow Q.ℒ_even _q).obj ⊗ D.hodge.ℰ_O _r, ⊤) →
      NarrowClassGroup F → HilbertHalfSpace F → ℂ
  anO_add : ∀ hpos φO hφO (q : ℕ) r s₁ s₂,
    anO hpos φO hφO q r (s₁ + s₂) = anO hpos φO hφO q r s₁ + anO hpos φO hφO q r s₂
  anO_smul : ∀ hpos φO hφO (q : ℕ) r (a : L.E.O') s₀,
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    anO hpos φO hφO q r (a • s₀) = φO a • anO hpos φO hφO q r s₀
  anO_holo : ∀ hpos φO hφO (q : ℕ) r s₀ c, IsHolomorphic (anO hpos φO hφO q r s₀ c)
  anO_gamma : ∀ hpos φO hφO (q : ℕ) r s₀ c γ, γ ∈ Gamma P 𝔫 c →
    slash (2 * (D.hodge.m * q + r.1) + 1 : ℤ) γ (anO hpos φO hφO q r s₀ c) =
      anO hpos φO hφO q r s₀ c
  anO_dia : ∀ hpos φO hφO (q : ℕ) r s₀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
    diamond 𝔫 𝔞 (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫 (anO hpos φO hφO q r s₀)) =
      ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
        (anO hpos φO hφO q r (sectionsAction ⊤
          (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (D.hodge.ρℰ_O r))
          (rayClassMk (narrowRayModulus 𝔫) 𝔞) s₀))
  anO_qExp : ∀ hpos φO hφO (q : ℕ) r s₀,
    qExp P (2 * (D.hodge.m * q + r.1) + 1 : ℤ)
      (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫 (anO hpos φO hφO q r s₀)) =
      QExpansion.map φO (qExpSecO q r s₀)
  anO_constTerm : ∀ hpos φO hφO (q : ℕ) r s₀,
    constTermMap P p (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
      (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫 (anO hpos φO hφO q r s₀)) =
      φO ∘ (bdryEvalO D hpos htrivO q r s₀).1

/-- Base-changed `uNorm` constructed unconditionally from `bdryTrivUnit`. -/
def uNormOfFrame {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (_r : Fin D.hodge.m) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → (extRing L.E R)ˣ :=
  uNormOfBdryAlgUnit (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos)
    (bdryTrivUnit D R hpos F_an.htrivO)

def qExpTensorMap {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    R' ⊗[L.E.O'] Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →ₗ[R']
      QExpansion F R' :=
  let R' := extRing L.E R
  letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  letI : Module L.E.O' (QExpansion F R') := Module.compHom _ (algebraMap L.E.O' R')
  letI : IsScalarTower L.E.O' R' (QExpansion F R') := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun s₀ ↦ c • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀)
          map_add' := fun s₁ s₂ ↦ by rw [(F_an.qExpSecO q r).map_add, map_add, smul_add]
          map_smul' := fun a s₀ ↦ by
            rw [(F_an.qExpSecO q r).map_smul, qExpMap_smul, RingHom.id_apply]
            change c • (algebraMap L.E.O' R' a •
                QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀)) =
              algebraMap L.E.O' R' a •
                (c • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀))
            rw [smul_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun s₀ ↦ by
        change (c₁ + c₂) • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀) =
          c₁ • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀) +
            c₂ • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀)
        rw [add_smul]
      map_smul' := fun r₁ c ↦ LinearMap.ext fun s₀ ↦ by
        change (r₁ * c) • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀) =
          r₁ • (c • QExpansion.map (algebraMap L.E.O' R') (F_an.qExpSecO q r s₀))
        rw [mul_smul] }

/-- Base-changed algebraic `q`-expansion section map `qExpSec`. -/
def qExpSecOfFrame {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) :
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) → QExpansion F (extRing L.E R) :=
  fun s ↦ qExpTensorMap F_an R q r ((hodgeSectionsPullbackEquiv D R hpos q r).symm s)

def anTensorMap {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (φ' : extRing L.E R →+* ℂ)
    (hφ : F_an.IsCanon (φ'.comp (algebraMap L.E.O' (extRing L.E R))))
    (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    letI : Module R' (NarrowClassGroup F → HilbertHalfSpace F → ℂ) := Module.compHom _ φ'
    R' ⊗[L.E.O'] Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →ₗ[R']
      (NarrowClassGroup F → HilbertHalfSpace F → ℂ) :=
  let R' := extRing L.E R
  let φO : L.E.O' →+* ℂ := φ'.comp (algebraMap L.E.O' R')
  letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  letI : Module R' (NarrowClassGroup F → HilbertHalfSpace F → ℂ) := Module.compHom _ φ'
  letI : Module L.E.O' (NarrowClassGroup F → HilbertHalfSpace F → ℂ) := Module.compHom _ φO
  letI : IsScalarTower L.E.O' R' (NarrowClassGroup F → HilbertHalfSpace F → ℂ) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun s₀ ↦ φ' c • F_an.anO hpos φO hφ q r s₀
          map_add' := fun s₁ s₂ ↦ by rw [F_an.anO_add, smul_add]
          map_smul' := fun a s₀ ↦ by
            rw [F_an.anO_smul, RingHom.id_apply]
            change φ' c • (φO a • F_an.anO hpos φO hφ q r s₀) =
              φO a • (φ' c • F_an.anO hpos φO hφ q r s₀)
            rw [smul_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun s₀ ↦ by
        change φ' (c₁ + c₂) • F_an.anO hpos φO hφ q r s₀ =
          φ' c₁ • F_an.anO hpos φO hφ q r s₀ + φ' c₂ • F_an.anO hpos φO hφ q r s₀
        rw [map_add, add_smul]
      map_smul' := fun r₁ c ↦ LinearMap.ext fun s₀ ↦ by
        change φ' (r₁ * c) • F_an.anO hpos φO hφ q r s₀ =
          φ' r₁ • (φ' c • F_an.anO hpos φO hφ q r s₀)
        rw [map_mul, mul_smul] }

def bdryEvalTensorMap {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    R' ⊗[L.E.O'] Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →ₗ[R']
      C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' :=
  let R' := extRing L.E R
  letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  letI : Module L.E.O' (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R') :=
    Module.compHom _ (algebraMap L.E.O' R')
  letI : IsScalarTower L.E.O' R' (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R') :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun s₀ ↦
            c • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
              (bdryEvalO D hpos F_an.htrivO q r s₀)
          map_add' := fun s₁ s₂ ↦ by rw [(bdryEvalO D hpos F_an.htrivO q r).map_add, map_add, smul_add]
          map_smul' := fun a s₀ ↦ by
            rw [(bdryEvalO D hpos F_an.htrivO q r).map_smul, cpkSpace_mapRingHom_smul, RingHom.id_apply]
            change c • (algebraMap L.E.O' R' a •
                C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
                  (bdryEvalO D hpos F_an.htrivO q r s₀)) =
              algebraMap L.E.O' R' a • (c •
                C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
                  (bdryEvalO D hpos F_an.htrivO q r s₀))
            rw [smul_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun s₀ ↦ by
        change (c₁ + c₂) • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
            (bdryEvalO D hpos F_an.htrivO q r s₀) =
          c₁ • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
            (bdryEvalO D hpos F_an.htrivO q r s₀) +
          c₂ • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
            (bdryEvalO D hpos F_an.htrivO q r s₀)
        rw [add_smul]
      map_smul' := fun r₁ c ↦ LinearMap.ext fun s₀ ↦ by
        change (r₁ * c) • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
            (bdryEvalO D hpos F_an.htrivO q r s₀) =
          r₁ • (c • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
            (bdryEvalO D hpos F_an.htrivO q r s₀))
        rw [mul_smul] }

lemma qExpTensorMap_tmul {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] (q : ℕ) (r : Fin D.hodge.m)
    (c : extRing L.E R)
    (s₀ : ↑Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    qExpTensorMap F_an R q r (c ⊗ₜ[L.E.O'] s₀) =
      c • QExpansion.map (algebraMap L.E.O' (extRing L.E R)) (F_an.qExpSecO q r s₀) := by
  let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  dsimp only [qExpTensorMap]
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl

lemma anTensorMap_tmul {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {D : S7OLevelBoundaryData P L Q} (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (φ' : extRing L.E R →+* ℂ)
    (hφ : F_an.IsCanon (φ'.comp (algebraMap L.E.O' (extRing L.E R))))
    (q : ℕ) (r : Fin D.hodge.m) (c : extRing L.E R)
    (s₀ : ↑Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    anTensorMap F_an R hpos φ' hφ q r (c ⊗ₜ[L.E.O'] s₀) =
      φ' c • F_an.anO hpos (φ'.comp (algebraMap L.E.O' (extRing L.E R))) hφ q r s₀ := by
  let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  let : Module (extRing L.E R) (NarrowClassGroup F → HilbertHalfSpace F → ℂ) :=
    Module.compHom _ φ'
  let : Module L.E.O' (NarrowClassGroup F → HilbertHalfSpace F → ℂ) :=
    Module.compHom _ (φ'.comp (algebraMap L.E.O' (extRing L.E R)))
  let : IsScalarTower L.E.O' (extRing L.E R) (NarrowClassGroup F → HilbertHalfSpace F → ℂ) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  dsimp only [anTensorMap]
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl

lemma bdryEvalTensorMap_tmul {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) (c : extRing L.E R)
    (s₀ : ↑Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    bdryEvalTensorMap D F_an R hpos q r (c ⊗ₜ[L.E.O'] s₀) =
      c • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' (extRing L.E R))
        (bdryEvalO D hpos F_an.htrivO q r s₀) := by
  let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  dsimp only [bdryEvalTensorMap]
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl

end OLevelFrame

end Lib.HilbertModularForms.Silliman.ConstTerm
