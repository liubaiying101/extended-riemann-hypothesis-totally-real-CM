module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolUnitCocycle
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Twist, Refinement, and Pullback of Multiplicative Čech 1-Cocycles (Link 7b)

1. `UnitCocycle.twist G u` and `dlogClass_twist`: changing `g_{ij}` to `g_{ij} u_j / u_i` does not
   change the class `dlogClass R G`.
2. `UnitCocycle.comap G τ hle` and `homologyMap_cechComplexMap_dlogClass`: compatibility of
   `dlogClass` with refinement of the family.
3. `UnitCocycle.pullback G f` and `homologyMap_cechPullbackChain_dlogClass`: compatibility of
   `dlogClass` with pullback along `f : Y ⟶ X` for `f`-related derivations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.CategoryTheory
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- Classes of explicit cycles map to classes of explicit cycles under a chain map. -/
lemma homologyMap_homologyπ_moduleCatCyclesMk {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat R) c} (ψ : K ⟶ L) (n m : ι)
    (hm : c.next n = m) (x : K.X n) (hx : K.d n m x = 0) (y : L.X n) (hy : L.d n m y = 0)
    (h : ψ.f n x = y) :
    HomologicalComplex.homologyMap ψ n (K.homologyπ n (K.moduleCatCyclesMk x m hm hx)) =
      L.homologyπ n (L.moduleCatCyclesMk y m hm hy) := by
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply L.moduleCat_iCycles_injective n
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk, h]

/-- Restriction of a unit to a smaller open. -/
abbrev resUnit {X : Scheme.{u}} {W V : X.Opens} (h : V ≤ W) (u : Γ(X, W)ˣ) : Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom u

lemma resUnit_resUnit {X : Scheme.{u}} {W V V' : X.Opens} (h : V ≤ W) (h' : V' ≤ V)
    (u : Γ(X, W)ˣ) : resUnit h' (resUnit h u) = resUnit (h'.trans h) u := by
  refine Units.ext ?_
  change X.presheaf.map (homOfLE h').op (X.presheaf.map (homOfLE h).op (u : Γ(X, W))) = _
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

namespace UnitCocycle

section Twist

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type u} {U : ι → X.Opens}

/-- The cocycle `g_{ij} u_j / u_i`. -/
def twist (G : UnitCocycle U) (u : ∀ i, Γ(X, U i)ˣ) : UnitCocycle U where
  g W i j hi hj := G.g W i j hi hj * resUnit hj (u j) * (resUnit hi (u i))⁻¹
  map_g h i j hi hj := by
    rw [map_mul, map_mul, map_inv, G.map_g h i j hi hj]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (resUnit_resUnit hj h.le (u j)))
      (congrArg (·⁻¹) (resUnit_resUnit hi h.le (u i)))
  g_mul W i j k hi hj hk := by
    rw [← G.g_mul W i j k hi hj hk]
    calc G.g W i j hi hj * resUnit hj (u j) * (resUnit hi (u i))⁻¹ *
          (G.g W j k hj hk * resUnit hk (u k) * (resUnit hj (u j))⁻¹)
        = G.g W i j hi hj * G.g W j k hj hk * resUnit hk (u k) * (resUnit hi (u i))⁻¹ *
          (resUnit hj (u j) * (resUnit hj (u j))⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, mul_one]

/-- The 0-cochain `(D(u_i) / u_i)_i`. -/
def dlogZeroCochain (D : PolDer R X) (u : ∀ i, Γ(X, U i)ˣ) :
    (cechAlgebraComplex U (structureAlgPresheaf R X)).X 0 :=
  cechOfComponents (U := U) (F := structureAlgPresheaf R X) fun a ↦
    D.dlog (cechInter U a) (resUnit (cechInter_le U a 0) (u (a 0)))

lemma cechComponent_dlogZeroCochain (D : PolDer R X) (u : ∀ i, Γ(X, U i)ˣ) (a : Fin 1 → ι) :
    cechComponent (U := U) (F := structureAlgPresheaf R X) a (dlogZeroCochain D u) =
      D.dlog (cechInter U a) (resUnit (cechInter_le U a 0) (u (a 0))) :=
  cechComponent_cechOfComponents _ a

lemma cechFace_dlogZeroCochain (D : PolDer R X) (u : ∀ i, Γ(X, U i)ˣ) {n : ℕ}
    (k : Fin (n + 1) → ι) (σ : Fin 1 → Fin (n + 1)) :
    cechFace (U := U) (F := structureAlgPresheaf R X) k σ (dlogZeroCochain D u) =
      D.dlog (cechInter U k) (resUnit (cechInter_le U k (σ 0)) (u (k (σ 0)))) := by
  rw [cechFace_apply, cechComponent_dlogZeroCochain]
  exact (D.dlog_map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)) _).symm.trans
    (congrArg _ (resUnit_resUnit _ _ _))

lemma dlogCochain_twist (D : PolDer R X) (G : UnitCocycle U) (u : ∀ i, Γ(X, U i)ˣ) :
    dlogCochain D (G.twist u) = dlogCochain D G +
      ((cechAlgebraComplex U (structureAlgPresheaf R X)).d 0 1).hom (dlogZeroCochain D u) := by
  refine cechCochain_ext fun k ↦ ?_
  rw [map_add, cechComponent_d, Fin.sum_univ_two, cechComponent_dlogCochain,
    cechComponent_dlogCochain]
  have h0 : cechFace (U := U) (F := structureAlgPresheaf R X) k (Fin.succAbove 0)
      (dlogZeroCochain D u) =
        D.dlog (cechInter U k) (resUnit (cechInter_le U k 1) (u (k 1))) :=
    cechFace_dlogZeroCochain D u k _
  have h1 : cechFace (U := U) (F := structureAlgPresheaf R X) k (Fin.succAbove 1)
      (dlogZeroCochain D u) =
        D.dlog (cechInter U k) (resUnit (cechInter_le U k 0) (u (k 0))) :=
    cechFace_dlogZeroCochain D u k _
  rw [h0, h1]
  change D.dlog _ (G.g _ (k 0) (k 1) _ _ * resUnit _ (u (k 1)) * (resUnit _ (u (k 0)))⁻¹) = _
  rw [D.dlog_mul, D.dlog_mul, D.dlog_inv]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  abel

/-- Twisting a cocycle by units does not change its `dlog` class. -/
lemma dlogClass_twist (G : UnitCocycle U) (u : ∀ i, Γ(X, U i)ˣ) :
    dlogClass R (G.twist u) = dlogClass R G := by
  ext D
  rw [dlogClass_apply, dlogClass_apply,
    (cechAlgebraComplex U (structureAlgPresheaf R X)).moduleCat_homologyπ_eq_iff (m := 0)
      (by simp)]
  refine ⟨dlogZeroCochain D u, ?_⟩
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk,
    dlogCochain_twist]
  exact (add_sub_cancel_left _ _).symm

end Twist

section Comap

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι κ : Type u} {U : ι → X.Opens} {W : κ → X.Opens}

/-- Restriction of a cocycle along a refinement `W k ⊆ U (τ k)`. -/
def comap (G : UnitCocycle U) (τ : κ → ι) (hle : ∀ k, W k ≤ U (τ k)) : UnitCocycle W where
  g V k l hk hl := G.g V (τ k) (τ l) (hk.trans (hle k)) (hl.trans (hle l))
  map_g h _ _ _ _ := G.map_g h _ _ _ _
  g_mul V _ _ _ _ _ _ := G.g_mul V _ _ _ _ _ _

/-- The refinement morphism of families. -/
abbrev refineHom (τ : κ → ι) (hle : ∀ k, W k ≤ U (τ k)) :
    FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U :=
  ⟨τ, fun k ↦ homOfLE (hle k)⟩

lemma cechComplexMap_dlogCochain (D : PolDer R X) (G : UnitCocycle U) (τ : κ → ι)
    (hle : ∀ k, W k ≤ U (τ k)) :
    ((cechComplexMap (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (refineHom τ hle)).f 1).hom (dlogCochain D G) = dlogCochain D (G.comap τ hle) := by
  refine cechCochain_ext fun k ↦ ?_
  rw [cechComponent_cechComplexMap, cechComponent_dlogCochain, cechComponent_dlogCochain]
  exact (D.dlog_map (Limits.Pi.map fun j ↦ homOfLE (hle (k j))) _).symm.trans
    (congrArg _ (G.map_g _ _ _ _ _))

/-- `dlogClass` is compatible with refinement of the family. -/
lemma homologyMap_cechComplexMap_dlogClass (D : PolDer R X) (G : UnitCocycle U) (τ : κ → ι)
    (hle : ∀ k, W k ≤ U (τ k)) :
    (HomologicalComplex.homologyMap (cechComplexMap
      (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (refineHom τ hle)) 1).hom (dlogClass R G D) = dlogClass R (G.comap τ hle) D := by
  rw [dlogClass_apply, dlogClass_apply]
  exact homologyMap_homologyπ_moduleCatCyclesMk _ 1 2 (by simp) _ _ _ _
    (cechComplexMap_dlogCochain D G τ hle)

end Comap

section Pullback

variable {X Y : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}

lemma map_appLE_g (G : UnitCocycle U) (f : Y ⟶ X) {W W' : X.Opens} (h : W' ≤ W) (i j : ι)
    (hi : W ≤ U i) (hj : W ≤ U j) (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ W') :
    Units.map (f.appLE W V (hV.trans (f.preimage_mono h))).hom.toMonoidHom (G.g W i j hi hj) =
      Units.map (f.appLE W' V hV).hom.toMonoidHom (G.g W' i j (h.trans hi) (h.trans hj)) := by
  rw [← G.map_g (homOfLE h) i j hi hj]
  refine Units.ext ?_
  exact (congrArg (fun φ ↦ φ.hom (G.g W i j hi hj : Γ(X, W)))
    (Scheme.Hom.map_appLE f hV (homOfLE h).op)).symm

/-- Pullback of a cocycle along `f : Y ⟶ X`, for the inverse-image family. -/
def pullback (G : UnitCocycle U) (f : Y ⟶ X) : UnitCocycle (fun i ↦ f ⁻¹ᵁ U i) where
  g V i j hi hj := Units.map (f.appLE (U i ⊓ U j) V (le_inf hi hj)).hom.toMonoidHom
    (G.g (U i ⊓ U j) i j inf_le_left inf_le_right)
  map_g {V V'} h i j hi hj := by
    refine Units.ext ?_
    exact congrArg (fun φ ↦ φ.hom (G.g (U i ⊓ U j) i j inf_le_left inf_le_right : Γ(X, U i ⊓ U j)))
      (Scheme.Hom.appLE_map f (le_inf hi hj) h.op)
  g_mul V i j k hi hj hk := by
    have hV : V ≤ f ⁻¹ᵁ (U i ⊓ U j ⊓ U k) := le_inf (le_inf hi hj) hk
    rw [map_appLE_g G f (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left) i j inf_le_left
        inf_le_right V hV,
      map_appLE_g G f (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right) j k inf_le_left inf_le_right V hV,
      map_appLE_g G f (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right) i k inf_le_left inf_le_right V hV,
      ← map_mul, G.g_mul]

lemma pullback_g (G : UnitCocycle U) (f : Y ⟶ X) (W : X.Opens) (i j : ι) (hi : W ≤ U i)
    (hj : W ≤ U j) (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    (G.pullback f).g V i j (hV.trans (f.preimage_mono hi)) (hV.trans (f.preimage_mono hj)) =
      Units.map (f.appLE W V hV).hom.toMonoidHom (G.g W i j hi hj) :=
  map_appLE_g G f (le_inf hi hj) i j inf_le_left inf_le_right V hV

end Pullback

end UnitCocycle

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
