module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
import Mathlib.Tactic.TypeStar

/-!
# Shared definitions for the away Hecke algebra of the supercuspidal JL transfer

Defines the generic group convolution operator `grpConvOp`, convolution of test functions
`grpConv`, the test-function predicate `IsGrpTestFn`, subgroup indicators `grpInd`, product test
functions `grpProdFn`, the away Hecke test functions `awayHeckeT`, `awayHeckeS` on
`quatAwaySubgroup D v₀`, and the local integrality predicates `AwayIntAt`, `AwayScalIntAt`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

/-- Right convolution operator `(φ · f)(g) = ∑_{q ∈ G/K} φ(q.out) • f(g * q.out)`. -/
def grpConvOp {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (K : Subgroup G)
    (φ : G → ℂ) (f : G → V) : G → V :=
  fun g ↦ ∑' q : G ⧸ K, φ q.out • f (g * q.out)

/-- Convolution `(φ₁ ⋆ φ₂)(g) = ∑_{q ∈ G/K} φ₁(q.out) φ₂(q.out⁻¹ g)` of test functions. -/
def grpConv {G : Type*} [Group G] (K : Subgroup G) (φ₁ φ₂ : G → ℂ) : G → ℂ :=
  fun g ↦ ∑' q : G ⧸ K, φ₁ q.out * φ₂ (q.out⁻¹ * g)

/-- `K`-bi-invariant functions with finite support modulo `K`. -/
def IsGrpTestFn {G : Type*} [Group G] (K : Subgroup G) (φ : G → ℂ) : Prop :=
  (∀ u ∈ K, ∀ g, φ (u * g) = φ g) ∧ (∀ u ∈ K, ∀ g, φ (g * u) = φ g) ∧
    Set.Finite {q : G ⧸ K | φ q.out ≠ 0}

/-- Indicator function of a subgroup. -/
def grpInd {G : Type*} [Group G] (K : Subgroup G) : G → ℂ := fun g ↦ if g ∈ K then 1 else 0

/-- Product test function `g ↦ ψ((e g).1) * f((e g).2)` along `e : G ≃* G₁ × G₂`. -/
def grpProdFn {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂] (e : G ≃* G₁ × G₂)
    (ψ : G₁ → ℂ) (f : G₂ → ℂ) : G → ℂ :=
  fun g ↦ ψ (e g).1 * f (e g).2

variable {F : Type} [Field F] [NumberField F]

/-- Single-place variant of `awayDiagT` using only `φ_w` at `w`. -/
def awayDiagTAt (D : QuatAlg F) (v₀ : New.FinPlace F) (w : New.FinPlace F) (hw : w ≠ v₀)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)) :
    quatAwaySubgroup D v₀ :=
  ⟨D.diagAtPlace w φ_w (New.uniformizer w) 1, evalAt_singleQuatUnit_ne'' D (Ne.symm hw) _⟩

/-- The element `diag(ϖ_w, 1)` at `w ≠ v₀` as an element of the away subgroup. -/
def awayDiagT (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (w : New.FinPlace F) (hw : w ≠ v₀) : quatAwaySubgroup D v₀ :=
  awayDiagTAt D v₀ w hw (φ w)

/-- Single-place variant of `awayDiagS` using only `φ_w` at `w`. -/
def awayDiagSAt (D : QuatAlg F) (v₀ : New.FinPlace F) (w : New.FinPlace F) (hw : w ≠ v₀)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)) :
    quatAwaySubgroup D v₀ :=
  ⟨D.diagAtPlace w φ_w (New.uniformizer w) (New.uniformizer w),
    evalAt_singleQuatUnit_ne'' D (Ne.symm hw) _⟩

/-- The central element `diag(ϖ_w, ϖ_w)` at `w ≠ v₀` as an element of the away subgroup. -/
def awayDiagS (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (w : New.FinPlace F) (hw : w ≠ v₀) : quatAwaySubgroup D v₀ :=
  awayDiagSAt D v₀ w hw (φ w)

/-- Single-place variant of `awayHeckeT` using only `φ_w` at `w`. -/
def awayHeckeTAt (D : QuatAlg F) (v₀ : New.FinPlace F) (K₀ : Subgroup D.QuatAdelic)
    (w : New.FinPlace F) (hw : w ≠ v₀)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)) :
    quatAwaySubgroup D v₀ → ℂ :=
  fun x ↦ if ∃ k₁ ∈ K_away_inf D v₀ K₀, ∃ k₂ ∈ K_away_inf D v₀ K₀,
    x = k₁ * awayDiagTAt D v₀ w hw φ_w * k₂ then 1 else 0

/-- Away test function of `T_w`: indicator of `K_away · diag(ϖ_w, 1) · K_away`. -/
def awayHeckeT (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K₀ : Subgroup D.QuatAdelic) (w : New.FinPlace F) (hw : w ≠ v₀) : quatAwaySubgroup D v₀ → ℂ :=
  awayHeckeTAt D v₀ K₀ w hw (φ w)

/-- Single-place variant of `awayHeckeS` using only `φ_w` at `w`. -/
def awayHeckeSAt (D : QuatAlg F) (v₀ : New.FinPlace F) (K₀ : Subgroup D.QuatAdelic)
    (w : New.FinPlace F) (hw : w ≠ v₀)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)) :
    quatAwaySubgroup D v₀ → ℂ :=
  fun x ↦ if (awayDiagSAt D v₀ w hw φ_w)⁻¹ * x ∈ K_away_inf D v₀ K₀ then 1 else 0

/-- Away test function of `S_w`: indicator of `diag(ϖ_w, ϖ_w) · K_away`. -/
def awayHeckeS (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K₀ : Subgroup D.QuatAdelic) (w : New.FinPlace F) (hw : w ≠ v₀) : quatAwaySubgroup D v₀ → ℂ :=
  awayHeckeSAt D v₀ K₀ w hw (φ w)

/-- `x ∈ D^{v₀}` has `q`-component in `GL₂(𝓞_q)` (under `φ q`). -/
def AwayIntAt (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (q : New.FinPlace F) (x : quatAwaySubgroup D v₀) : Prop :=
  Units.map (φ q).toMonoidHom (D.evalAt q x.1) ∈ New.localIntGL (Fin 2) q

/-- `x ∈ D^{v₀}` has `q`-component in `F_qˣ · GL₂(𝓞_q)` (under `φ q`). -/
def AwayScalIntAt (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (q : New.FinPlace F) (x : quatAwaySubgroup D v₀) : Prop :=
  ∃ c : (New.LocField q)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ *
    Units.map (φ q).toMonoidHom (D.evalAt q x.1) ∈ New.localIntGL (Fin 2) q

end Lib.HilbertGalois.SJL
