module

public import Lib.HilbertModularForms.Geometry.Crystalline.CechDeRham
public import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Tactic.Lemma

/-!
# Čech–de Rham Column Projection and Lifting Helpers

Provides `cechDeRhamColLiftHom` and elementwise column/wedge/cycle helper lemmas shared by
`DeRhamCup` and `DeRhamChernPairing`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Lift a family `A ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X q` into `(cechDeRhamCol R X U p).X q`. -/
def cechDeRhamColLiftHom (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (p q : ℕ) (A : ModuleCat.{u} R)
    (c : ∀ σ : OrderedTuple N p, A ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X q) :
    A ⟶ (cechDeRhamCol R X U p).X q :=
  let evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
  let F := Discrete.functor fun σ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U σ)
  let hlim : IsLimit (evalQ.mapCone (limit.cone F)) := isLimitOfPreserves evalQ (limit.isLimit F)
  hlim.lift { pt := A, π := Discrete.natTrans fun σ ↦ c σ.as }

/-- Degree-`q` projection from the `p`-th column onto factor `σ`. -/
def colProj {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N : ℕ} {U : Fin N → X.Opens} (p q : ℕ) (σ : OrderedTuple N p) :
    (cechDeRhamCol R X U p).X q ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X q :=
  (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q).map (Pi.π _ σ)

lemma col_ext {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N : ℕ} {U : Fin N → X.Opens} {p q : ℕ} {u v : (cechDeRhamCol R X U p).X q}
    (h : ∀ σ : OrderedTuple N p, (colProj p q σ).hom u = (colProj p q σ).hom v) : u = v := by
  let evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
  let F := Discrete.functor fun σ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U σ)
  let hlim : IsLimit (evalQ.mapCone (limit.cone F)) := isLimitOfPreserves evalQ (limit.isLimit F)
  have hhom : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ u) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ v) := by
    refine hlim.hom_ext fun ⟨σ⟩ ↦ ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    have hπ : (evalQ.mapCone (limit.cone F)).π.app ⟨σ⟩ = colProj p q σ := rfl
    change ((evalQ.mapCone (limit.cone F)).π.app ⟨σ⟩).hom (r • u) =
      ((evalQ.mapCone (limit.cone F)).π.app ⟨σ⟩).hom (r • v)
    rw [hπ]
    erw [(colProj p q σ).hom.map_smul, (colProj p q σ).hom.map_smul, h σ]
  simpa using congrArg (fun φ ↦ φ.hom (1 : R)) hhom

lemma colProj_colLiftHom {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N : ℕ} {U : Fin N → X.Opens} {p q : ℕ} {A : ModuleCat.{u} R}
    (c : ∀ σ : OrderedTuple N p, A ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X q)
    (σ : OrderedTuple N p) (a : A) :
    (colProj p q σ).hom ((cechDeRhamColLiftHom R X U p q A c).hom a) = (c σ).hom a := by
  let evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
  let F := Discrete.functor fun τ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U τ)
  let hlim : IsLimit (evalQ.mapCone (limit.cone F)) := isLimitOfPreserves evalQ (limit.isLimit F)
  exact ConcreteCategory.congr_hom
    (hlim.fac { pt := A, π := Discrete.natTrans fun τ ↦ c τ.as } ⟨σ⟩) a

lemma colLiftHom_one_eq_add {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {N : ℕ} {U : Fin N → X.Opens} {p q : ℕ}
    (c₁ c₂ c₃ : ∀ σ : OrderedTuple N p,
      ModuleCat.of R R ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X q)
    (h : ∀ σ, (c₃ σ).hom (1 : R) = (c₁ σ).hom (1 : R) + (c₂ σ).hom (1 : R)) :
    (cechDeRhamColLiftHom R X U p q (ModuleCat.of R R) c₃).hom (1 : R) =
      (cechDeRhamColLiftHom R X U p q (ModuleCat.of R R) c₁).hom (1 : R) +
      (cechDeRhamColLiftHom R X U p q (ModuleCat.of R R) c₂).hom (1 : R) :=
  col_ext fun σ ↦ by rw [map_add, colProj_colLiftHom, colProj_colLiftHom, colProj_colLiftHom, h σ]

lemma colLiftHom_one_eq_smul {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {N : ℕ} {U : Fin N → X.Opens} {p q : ℕ} (r : R)
    (c₁ c₂ : ∀ σ : OrderedTuple N p,
      ModuleCat.of R R ⟶ (affineDeRhamComplex R X (tupleOpen U σ)).X q)
    (h : ∀ σ, (c₂ σ).hom (1 : R) = r • (c₁ σ).hom (1 : R)) :
    (cechDeRhamColLiftHom R X U p q (ModuleCat.of R R) c₂).hom (1 : R) =
      r • (cechDeRhamColLiftHom R X U p q (ModuleCat.of R R) c₁).hom (1 : R) :=
  col_ext fun σ ↦ by rw [map_smul, colProj_colLiftHom, colProj_colLiftHom, h σ]

lemma ofHom_toSpanSingleton_one {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (w : M) :
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R M w)).hom (1 : R) = w :=
  one_smul R w

lemma wedge_r_smul_left {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {q₁ q₂ : ℕ}
    (r : R) (a : TauCeti.DeRham.Forms R S q₁) (b : TauCeti.DeRham.Forms R S q₂) :
    exteriorPower.wedge S Ω[S⁄R] q₁ q₂ (r • a) b = r • exteriorPower.wedge S Ω[S⁄R] q₁ q₂ a b := by
  rw [← algebraMap_smul S r a, map_smul, LinearMap.smul_apply, algebraMap_smul]

lemma wedge_r_smul_right {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {q₁ q₂ : ℕ}
    (r : R) (a : TauCeti.DeRham.Forms R S q₁) (b : TauCeti.DeRham.Forms R S q₂) :
    exteriorPower.wedge S Ω[S⁄R] q₁ q₂ a (r • b) = r • exteriorPower.wedge S Ω[S⁄R] q₁ q₂ a b := by
  rw [← algebraMap_smul S r b, map_smul, algebraMap_smul]

lemma cyclesMk_iCycles {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℕ)
    (z : K.X 2) (hz : K.d 2 3 z = 0) :
    ((K.iCycles 2).hom (K.cyclesMk z 3 (by simp) hz)) = z :=
  K.i_cyclesMk z 3 (by simp) hz

end Lib.HilbertModularForms.Geometry.Crystalline
