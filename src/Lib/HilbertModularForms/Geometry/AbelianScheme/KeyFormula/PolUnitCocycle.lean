module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolDer
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechCup
import Mathlib.Tactic.Lemma

/-!
# Logarithmic Derivative of a Multiplicative Čech 1-Cocycle (Link 7b)

For a scheme `X` over `Spec R` and a family of opens `U : ι → X.Opens`:

1. `UnitCocycle U`: a multiplicative Čech 1-cocycle of units `g_{ij}` on all opens contained in
   `U i ⊓ U j`, compatible with restriction.
2. `dlogCochain D G`: the Čech 1-cochain `(D(g_{ij}) / g_{ij})` of `𝒪_X` for a global derivation
   `D : PolDer R X`; `d_dlogCochain`: it is a cocycle.
3. `dlogClass G : PolDer R X →ₗ[R] Ȟ¹(U, 𝒪_X)`: its `R`-linear class map.
4. `dlogClass_eq_zero_iff`: the class vanishes iff `D(g_{ij}) / g_{ij} = b_j - b_i` for a
   0-cochain `b`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.CategoryTheory
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- A multiplicative Čech 1-cocycle of units for the family `U`: units `g W i j` on every open
`W ⊆ U i ⊓ U j`, compatible with restriction, with `g_{ij} g_{jk} = g_{ik}`. -/
structure UnitCocycle {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) where
  /-- The transition unit from `i` to `j` on `W`. -/
  g : ∀ (W : X.Opens) (i j : ι), W ≤ U i → W ≤ U j → Γ(X, W)ˣ
  map_g : ∀ {W V : X.Opens} (h : V ⟶ W) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j),
    Units.map (X.presheaf.map h.op).hom.toMonoidHom (g W i j hi hj) =
      g V i j (h.le.trans hi) (h.le.trans hj)
  g_mul : ∀ (W : X.Opens) (i j k : ι) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    g W i j hi hj * g W j k hj hk = g W i k hi hk

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type u} (U : ι → X.Opens)

/-- The Čech intersection `U (a 0) ⊓ ⋯ ⊓ U (a n)`. -/
abbrev cechInter {n : ℕ} (a : Fin (n + 1) → ι) : X.Opens := ∏ᶜ fun j ↦ U (a j)

lemma cechInter_le {n : ℕ} (a : Fin (n + 1) → ι) (m : Fin (n + 1)) : cechInter U a ≤ U (a m) :=
  (Pi.π (fun j ↦ U (a j)) m).le

variable {U}

/-- The Čech 1-cochain `(D(g_{ij}) / g_{ij})_{ij}` of `𝒪_X`. -/
def dlogCochain (D : PolDer R X) (G : UnitCocycle U) :
    (cechAlgebraComplex U (structureAlgPresheaf R X)).X 1 :=
  cechOfComponents (U := U) (F := structureAlgPresheaf R X) fun a ↦
    D.dlog (cechInter U a) (G.g _ (a 0) (a 1) (cechInter_le U a 0) (cechInter_le U a 1))

lemma cechComponent_dlogCochain (D : PolDer R X) (G : UnitCocycle U) (a : Fin 2 → ι) :
    cechComponent (U := U) (F := structureAlgPresheaf R X) a (dlogCochain D G) =
      D.dlog (cechInter U a) (G.g _ (a 0) (a 1) (cechInter_le U a 0) (cechInter_le U a 1)) :=
  cechComponent_cechOfComponents _ a

lemma cechFace_dlogCochain (D : PolDer R X) (G : UnitCocycle U) {n : ℕ} (k : Fin (n + 1) → ι)
    (σ : Fin 2 → Fin (n + 1)) :
    cechFace (U := U) (F := structureAlgPresheaf R X) k σ (dlogCochain D G) =
      D.dlog (cechInter U k)
        (G.g _ (k (σ 0)) (k (σ 1)) (cechInter_le U k (σ 0)) (cechInter_le U k (σ 1))) := by
  rw [cechFace_apply, cechComponent_dlogCochain]
  exact (D.dlog_map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)) _).symm.trans
    (congrArg _ (G.map_g _ _ _ _ _))

/-- `dlogCochain D G` is a Čech cocycle. -/
lemma d_dlogCochain (D : PolDer R X) (G : UnitCocycle U) :
    ((cechAlgebraComplex U (structureAlgPresheaf R X)).d 1 2).hom (dlogCochain D G) = 0 := by
  refine cechCochain_ext fun k ↦ ?_
  rw [cechComponent_d, map_zero, Fin.sum_univ_three]
  have h0 : cechFace (U := U) (F := structureAlgPresheaf R X) k (Fin.succAbove 0)
      (dlogCochain D G) = D.dlog (cechInter U k)
        (G.g _ (k 1) (k 2) (cechInter_le U k 1) (cechInter_le U k 2)) :=
    cechFace_dlogCochain D G k _
  have h1 : cechFace (U := U) (F := structureAlgPresheaf R X) k (Fin.succAbove 1)
      (dlogCochain D G) = D.dlog (cechInter U k)
        (G.g _ (k 0) (k 2) (cechInter_le U k 0) (cechInter_le U k 2)) :=
    cechFace_dlogCochain D G k _
  have h2 : cechFace (U := U) (F := structureAlgPresheaf R X) k (Fin.succAbove 2)
      (dlogCochain D G) = D.dlog (cechInter U k)
        (G.g _ (k 0) (k 1) (cechInter_le U k 0) (cechInter_le U k 1)) :=
    cechFace_dlogCochain D G k _
  rw [h0, h1, h2, ← G.g_mul _ (k 0) (k 1) (k 2) (cechInter_le U k 0) (cechInter_le U k 1)
    (cechInter_le U k 2), D.dlog_mul]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, even_two, Even.neg_pow,
    one_pow]
  abel

variable (R) in
/-- `D ↦ dlogCochain D G` as an `R`-linear map. -/
def dlogCochainHom (G : UnitCocycle U) :
    PolDer R X →ₗ[R] (cechAlgebraComplex U (structureAlgPresheaf R X)).X 1 where
  toFun D := dlogCochain D G
  map_add' D E := cechCochain_ext fun a ↦ by
    rw [map_add, cechComponent_dlogCochain, cechComponent_dlogCochain,
      cechComponent_dlogCochain, PolDer.dlog_add]
    rfl
  map_smul' r D := cechCochain_ext fun a ↦ by
    rw [map_smul, cechComponent_dlogCochain, cechComponent_dlogCochain, PolDer.dlog_smul]
    rfl

variable (R) in
/-- The `R`-linear Čech class map `D ↦ [(D(g_{ij}) / g_{ij})] ∈ Ȟ¹(U, 𝒪_X)`. -/
def dlogClass (G : UnitCocycle U) :
    PolDer R X →ₗ[R] (cechAlgebraComplex U (structureAlgPresheaf R X)).homology 1 :=
  (cechAlgebraComplex U (structureAlgPresheaf R X)).moduleCatHomologyClass (m := 2) (by simp)
    (dlogCochainHom R G) (fun D ↦ d_dlogCochain D G)

lemma dlogClass_apply (G : UnitCocycle U) (D : PolDer R X) :
    dlogClass R G D =
      (cechAlgebraComplex U (structureAlgPresheaf R X)).homologyπ 1
        ((cechAlgebraComplex U (structureAlgPresheaf R X)).moduleCatCyclesMk (dlogCochain D G) 2
          (by simp) (d_dlogCochain D G)) :=
  (cechAlgebraComplex U (structureAlgPresheaf R X)).moduleCatHomologyClass_apply (by simp)
    (dlogCochainHom R G) (fun D ↦ d_dlogCochain D G) D

/-- The class `dlogClass R G D` vanishes iff the cocycle `(D(g_{ij}) / g_{ij})` is the Čech
coboundary of a 0-cochain. -/
lemma dlogClass_eq_zero_iff (G : UnitCocycle U) (D : PolDer R X) :
    dlogClass R G D = 0 ↔
      ∃ b : (cechAlgebraComplex U (structureAlgPresheaf R X)).X 0,
        ((cechAlgebraComplex U (structureAlgPresheaf R X)).d 0 1).hom b = dlogCochain D G := by
  rw [dlogClass_apply,
    (cechAlgebraComplex U (structureAlgPresheaf R X)).moduleCat_homologyπ_eq_zero_iff (m := 0)
      (by simp)]
  refine exists_congr fun b ↦ ?_
  rw [← ((cechAlgebraComplex U (structureAlgPresheaf R X)).moduleCat_iCycles_injective 1).eq_iff,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]

end

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
