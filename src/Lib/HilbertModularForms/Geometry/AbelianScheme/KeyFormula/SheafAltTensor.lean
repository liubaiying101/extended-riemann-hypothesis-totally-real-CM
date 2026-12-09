module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexDetNaturality
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExact
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.NormalLineBundleTriv
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.StalkGeneric
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TensorPowStalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Alternating Tensor Products of Invertible Sheaves and Stalk Specialization (Link 6)

Defines recursive alternating tensor products `sheafEvenTensor` and `sheafOddTensor` of a family
of invertible sheaves `L : ℕ → InvertibleSheaf S`, matching `FieldComplexDet.evenTensor` and
`FieldComplexDet.oddTensor` on stalks at every point `x : S`, and proves compatibility with
`stalkToGeneric` (`y ↦ genericPoint S`) for tensor products, `tensorPow`, `det`, and alternating
tensor products.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Recursive Alternating Tensor Products of Invertible Sheaves -/

/-- Tensor product of `L k` over even `k < n` in `InvertibleSheaf S`. -/
def sheafEvenTensor {S : Scheme.{0}} (L : ℕ → InvertibleSheaf S) : ℕ → InvertibleSheaf S
  | 0 => 𝟙_ (InvertibleSheaf S)
  | k + 1 => if Even k then sheafEvenTensor L k ⊗ L k else sheafEvenTensor L k

/-- Tensor product of `L k` over odd `k < n` in `InvertibleSheaf S`. -/
def sheafOddTensor {S : Scheme.{0}} (L : ℕ → InvertibleSheaf S) : ℕ → InvertibleSheaf S
  | 0 => 𝟙_ (InvertibleSheaf S)
  | k + 1 => if Odd k then sheafOddTensor L k ⊗ L k else sheafOddTensor L k

lemma mk_sheafEvenTensor_mul_inv_sheafOddTensor {S : Scheme.{0}}
    (L : ℕ → InvertibleSheaf S) (n : ℕ) :
    LineBundleClass.mk (sheafEvenTensor L n) * (LineBundleClass.mk (sheafOddTensor L n))⁻¹ =
      ∏ k ∈ Finset.range n, (LineBundleClass.mk (L k)) ^ ((-1 : ℤ) ^ k) := by
  induction n with
  | zero =>
    change LineBundleClass.mk (𝟙_ (InvertibleSheaf S)) *
      (LineBundleClass.mk (𝟙_ (InvertibleSheaf S)))⁻¹ = 1
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    by_cases hk : Even k
    · have hkO : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
      have hsign : (-1 : ℤ) ^ k = 1 := hk.neg_one_pow
      simp only [sheafEvenTensor, sheafOddTensor, hk, hkO, ↓reduceIte, hsign, zpow_one]
      change LineBundleClass.mk (sheafEvenTensor L k ⊗ L k) * _ = _
      rw [LineBundleClass.mk_tensorObj, mul_right_comm]
    · have hkO : Odd k := Nat.not_even_iff_odd.mp hk
      have hsign : (-1 : ℤ) ^ k = -1 := hkO.neg_one_pow
      simp only [sheafEvenTensor, sheafOddTensor, hk, hkO, ↓reduceIte, hsign, zpow_neg_one]
      change _ * (LineBundleClass.mk (sheafOddTensor L k ⊗ L k))⁻¹ = _
      rw [LineBundleClass.mk_tensorObj, mul_inv, mul_assoc]

/-! ### 2. `stalkToGeneric` Compatibility for Unit, Tensor, `tensorPow`, and `det` -/

section StalkCompat

variable {S : Scheme.{0}} [IsIntegral S]

lemma unitStalkEquiv_stalkToGeneric (y : S) (r : S.presheaf.stalk y) :
    unitStalkEquiv S (genericPoint S)
        (stalkToGeneric (𝟙_ S.Modules) y ((unitStalkEquiv S y).symm r)) =
      algebraMap (S.presheaf.stalk y) S.functionField r := by
  obtain ⟨U, hyU, a, rfl⟩ := S.presheaf.exists_germ_eq r
  let a' : Γ(𝟙_ S.Modules, U) := a
  have h1 : (unitStalkEquiv S y).symm (S.presheaf.germ U y hyU a) =
      (𝟙_ S.Modules).presheaf.germ U y hyU a' := by
    apply (unitStalkEquiv S y).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (unitStalkEquiv_germ S y U hyU a').symm
  rw [h1, stalkToGeneric_germ (𝟙_ S.Modules) U y hyU a']
  exact (unitStalkEquiv_germ S (genericPoint S) U
      ((genericPoint_specializes y).mem_open U.isOpen hyU) a').trans
    (TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hyU
      (genericPoint_specializes y) a).symm

/-- Wrapper around `tensorStalkEquivMonoidal` with ring `S.presheaf.stalk x` syntactically. -/
def tensorStalkEquiv (M N : S.Modules) (x : S) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      M.presheaf.stalk x ⊗[S.presheaf.stalk x] N.presheaf.stalk x :=
  TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf M N x

/-- Stalk linear equivalence induced by an isomorphism in `S.Modules`. -/
def isoStalkEquiv {M₁ M₂ : S.Modules} (e : M₁ ≅ M₂) (x : S) :
    M₁.presheaf.stalk x ≃ₗ[S.presheaf.stalk x] M₂.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (e.hom.stalkₗ x) (e.inv.stalkₗ x)
    (by ext m; simp [← Hom.stalkₗ_comp]) (by ext m; simp [← Hom.stalkₗ_comp])

lemma tensorStalkEquivMonoidal_stalkToGeneric (M N : S.Modules) (y : S)
    (a : M.presheaf.stalk y) (b : N.presheaf.stalk y) :
    tensorStalkEquiv M N (genericPoint S)
        (stalkToGeneric (M ⊗ N) y ((tensorStalkEquiv M N y).symm (a ⊗ₜ b))) =
      stalkToGeneric M y a ⊗ₜ[S.functionField] stalkToGeneric N y b := by
  obtain ⟨U, hyU, s₁, rfl⟩ := M.presheaf.exists_germ_eq a
  obtain ⟨V, hyV, s₂, rfl⟩ := N.presheaf.exists_germ_eq b
  let W : S.Opens := U ⊓ V
  have hyW : y ∈ W := ⟨hyU, hyV⟩
  have hηW : genericPoint S ∈ W := (genericPoint_specializes y).mem_open W.isOpen hyW
  let s₁' : Γ(M, W) := M.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op s₁
  let s₂' : Γ(N, W) := N.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op s₂
  have hs₁ : M.presheaf.germ U y hyU s₁ = M.presheaf.germ W y hyW s₁' :=
    (M.presheaf.germ_res_apply (homOfLE inf_le_left) y hyW s₁).symm
  have hs₂ : N.presheaf.germ V y hyV s₂ = N.presheaf.germ W y hyW s₂' :=
    (N.presheaf.germ_res_apply (homOfLE inf_le_right) y hyW s₂).symm
  have hsym := TauCeti.SheafOfModules.tensorStalkEquivMonoidal_symm_tmul_germ S.sheaf M N y W hyW s₁' s₂'
  have hη := TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ S.sheaf M N (genericPoint S) W hηW s₁' s₂'
  rw [hs₁, hs₂]
  have hstep1 := (congrArg (stalkToGeneric (M ⊗ N) y) hsym).trans (stalkToGeneric_germ (M ⊗ N) W y hyW _)
  exact (congrArg (tensorStalkEquiv M N (genericPoint S)) hstep1).trans
    (hη.trans (by rw [stalkToGeneric_germ, stalkToGeneric_germ]; rfl))

/-- Stalk equivalence for `TauCeti.tensorPow L d` is compatible with `stalkToGeneric`. -/
lemma tensorPowStalkEquiv_stalkToGeneric (L : S.Modules) (y : S) (d : ℕ)
    (v : Fin d → L.presheaf.stalk y) :
    tensorPowStalkEquiv L (genericPoint S) d
        (stalkToGeneric (TauCeti.tensorPow L d) y
          ((tensorPowStalkEquiv L y d).symm (modTensorPowMk v))) =
      modTensorPowMk (A := S.functionField) (fun i ↦ stalkToGeneric L y (v i)) := by
  induction d with
  | zero =>
    change unitStalkEquiv S (genericPoint S)
        (stalkToGeneric (𝟙_ S.Modules) y ((unitStalkEquiv S y).symm (1 : S.presheaf.stalk y))) = 1
    rw [unitStalkEquiv_stalkToGeneric, map_one]
  | succ n ih =>
    have hsym : (tensorPowStalkEquiv L y (n + 1)).symm (modTensorPowMk v) =
        (tensorStalkEquiv L (TauCeti.tensorPow L n) y).symm
          (v 0 ⊗ₜ (tensorPowStalkEquiv L y n).symm (modTensorPowMk (fun i ↦ v i.succ))) := by
      apply (tensorPowStalkEquiv L y (n + 1)).injective
      rw [LinearEquiv.apply_symm_apply]; symm
      change (TensorProduct.congr (LinearEquiv.refl (S.presheaf.stalk y) (L.presheaf.stalk y))
          (tensorPowStalkEquiv L y n))
          ((tensorStalkEquiv L (TauCeti.tensorPow L n) y)
            ((tensorStalkEquiv L (TauCeti.tensorPow L n) y).symm _)) = _
      have happ := (tensorStalkEquiv L (TauCeti.tensorPow L n) y).apply_symm_apply
        (v 0 ⊗ₜ (tensorPowStalkEquiv L y n).symm (modTensorPowMk (fun i ↦ v i.succ)))
      refine (congrArg (TensorProduct.congr
        (LinearEquiv.refl (S.presheaf.stalk y) (L.presheaf.stalk y)) (tensorPowStalkEquiv L y n)) happ).trans ?_
      refine (TensorProduct.congr_tmul (LinearEquiv.refl (S.presheaf.stalk y) (L.presheaf.stalk y))
        (tensorPowStalkEquiv L y n) (v 0) _).trans ?_
      rw [LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]; rfl
    rw [hsym]
    have h1 := tensorStalkEquivMonoidal_stalkToGeneric L (TauCeti.tensorPow L n) y
      (v 0) ((tensorPowStalkEquiv L y n).symm (modTensorPowMk (fun i ↦ v i.succ)))
    change (TensorProduct.congr (LinearEquiv.refl S.functionField (L.presheaf.stalk (genericPoint S)))
        (tensorPowStalkEquiv L (genericPoint S) n))
        ((tensorStalkEquiv L (TauCeti.tensorPow L n) (genericPoint S))
          (stalkToGeneric (L ⊗ TauCeti.tensorPow L n) y _)) = _
    refine (congrArg (TensorProduct.congr
      (LinearEquiv.refl S.functionField (L.presheaf.stalk (genericPoint S)))
      (tensorPowStalkEquiv L (genericPoint S) n)) h1).trans ?_
    refine (TensorProduct.congr_tmul (LinearEquiv.refl S.functionField (L.presheaf.stalk (genericPoint S)))
      (tensorPowStalkEquiv L (genericPoint S) n) _ _).trans ?_
    rw [LinearEquiv.refl_apply, ih]; rfl

/-- Canonical stalk equivalence `(det E)_x ≃ₗ[𝒪_{S,x}] ⋀^r (E_x)` for constant-rank `E`. -/
def detStalkEquiv (E : FiniteLocallyFreeSheaf S) {r : ℕ} (hr : ∀ x : S, E.rank x = r) (x : S) :
    (FiniteLocallyFreeSheaf.det E).obj.presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      ⋀[S.presheaf.stalk x]^r (E.obj.presheaf.stalk x) :=
  (isoStalkEquiv (det_obj_iso_exteriorPower E hr) x).trans
    (E.obj.exteriorPowerStalkEquiv (R := S.sheaf) x r)

/-- `detStalkEquiv` is compatible with `stalkToGeneric` on `exteriorPower.ιMulti`. -/
lemma detStalkEquiv_stalkToGeneric (E : FiniteLocallyFreeSheaf S) {r : ℕ}
    (hr : ∀ x : S, E.rank x = r) (y : S) (v : Fin r → E.obj.presheaf.stalk y) :
    detStalkEquiv E hr (genericPoint S)
        (stalkToGeneric (FiniteLocallyFreeSheaf.det E).obj y
          ((detStalkEquiv E hr y).symm (exteriorPower.ιMulti (S.presheaf.stalk y) r v))) =
      exteriorPower.ιMulti S.functionField r (fun i ↦ stalkToGeneric E.obj y (v i)) := by
  choose U hyU m hm using fun i : Fin r ↦ E.obj.presheaf.exists_germ_eq (v i)
  let W : S.Opens := Finset.univ.inf U
  have hyW : y ∈ W := by
    have : ∀ s : Finset (Fin r), y ∈ s.inf U := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => trivial
      | insert a s _ ih => rw [Finset.inf_insert]; exact ⟨hyU a, ih⟩
    exact this Finset.univ
  have hηW : genericPoint S ∈ W := (genericPoint_specializes y).mem_open W.isOpen hyW
  let mW (i : Fin r) : Γ(E.obj, W) :=
    E.obj.presheaf.map (homOfLE (Finset.inf_le (Finset.mem_univ i) : W ≤ U i)).op (m i)
  have hmW (i : Fin r) : v i = E.obj.presheaf.germ W y hyW (mW i) :=
    (hm i).symm.trans (E.obj.presheaf.germ_res_apply (homOfLE (Finset.inf_le (Finset.mem_univ i))) y hyW (m i)).symm
  have hv_eq : v = fun i ↦ E.obj.presheaf.germ W y hyW (mW i) := funext hmW
  rw [hv_eq]
  let eIso := det_obj_iso_exteriorPower E hr
  let F : S.Modules := (SheafOfModules.exteriorPower S.sheaf r).obj E.obj
  have h1 : (E.obj.exteriorPowerStalkEquiv (R := S.sheaf) y r).symm
        (exteriorPower.ιMulti (S.presheaf.stalk y) r (fun i ↦ E.obj.presheaf.germ W y hyW (mW i))) =
      F.presheaf.germ W y hyW (E.obj.exteriorPowerMk (R := S.sheaf) (op W) mW) :=
    E.obj.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := S.sheaf) y r W hyW mW
  change (E.obj.exteriorPowerStalkEquiv (R := S.sheaf) (genericPoint S) r)
      ((isoStalkEquiv eIso (genericPoint S))
        (stalkToGeneric (FiniteLocallyFreeSheaf.det E).obj y
          ((isoStalkEquiv eIso y).symm
            ((E.obj.exteriorPowerStalkEquiv (R := S.sheaf) y r).symm
              (exteriorPower.ιMulti (S.presheaf.stalk y) r (fun i ↦ E.obj.presheaf.germ W y hyW (mW i))))))) = _
  rw [h1]
  have hnat : stalkToGeneric (FiniteLocallyFreeSheaf.det E).obj y
        ((isoStalkEquiv eIso y).symm
          (F.presheaf.germ W y hyW (E.obj.exteriorPowerMk (R := S.sheaf) (op W) mW))) =
      (isoStalkEquiv eIso (genericPoint S)).symm
        (stalkToGeneric F y (F.presheaf.germ W y hyW (E.obj.exteriorPowerMk (R := S.sheaf) (op W) mW))) :=
    stalkToGeneric_naturality eIso.inv y _
  have hstep : (isoStalkEquiv eIso (genericPoint S))
        (stalkToGeneric (FiniteLocallyFreeSheaf.det E).obj y
          ((isoStalkEquiv eIso y).symm
            (F.presheaf.germ W y hyW (E.obj.exteriorPowerMk (R := S.sheaf) (op W) mW)))) =
      F.presheaf.germ W (genericPoint S) hηW (E.obj.exteriorPowerMk (R := S.sheaf) (op W) mW) := by
    rw [hnat, LinearEquiv.apply_symm_apply]
    exact stalkToGeneric_germ F W y hyW (E.obj.exteriorPowerMk (R := S.sheaf) (op W) mW)
  refine (congrArg (E.obj.exteriorPowerStalkEquiv (R := S.sheaf) (genericPoint S) r) hstep).trans ?_
  have h2 := E.obj.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := S.sheaf) (genericPoint S) r W hηW mW
  refine (congrArg (E.obj.exteriorPowerStalkEquiv (R := S.sheaf) (genericPoint S) r) h2.symm).trans ?_
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  congr 1; funext i; exact (stalkToGeneric_germ E.obj W y hyW (mW i)).symm

/-! ### 3. Stalk Equivalences for `sheafEvenTensor` and `sheafOddTensor` -/

def stalkCastEquiv {M₁ M₂ : S.Modules} (x : S) (h : M₁ = M₂) :
    M₁.presheaf.stalk x ≃ₗ[S.presheaf.stalk x] M₂.presheaf.stalk x := by
  subst h; exact LinearEquiv.refl _ _

/-- Stalk equivalence `(sheafEvenTensor L n)_x ≃ₗ evenTensor 𝒪_{S,x} (fun k ↦ (L k)_x) n`. -/
def sheafEvenTensorStalkEquiv (L : ℕ → InvertibleSheaf S) (x : S) :
    ∀ n, (sheafEvenTensor L n).obj.presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      evenTensor (S.presheaf.stalk x) (fun k ↦ (L k).obj.presheaf.stalk x) n
  | 0 => unitStalkEquiv S x
  | k + 1 =>
    if hk : Even k then
      have hS : (sheafEvenTensor L (k + 1)).obj = (sheafEvenTensor L k).obj ⊗ (L k).obj := by
        dsimp only [sheafEvenTensor]; simp only [hk, ↓reduceIte]; rfl
      have hT : ModuleCat.of (S.presheaf.stalk x)
            (evenTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) k ⊗[S.presheaf.stalk x]
              (L k).obj.presheaf.stalk x) =
          evenTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) (k + 1) := by
        dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      (stalkCastEquiv x hS).trans <|
        (tensorStalkEquiv (sheafEvenTensor L k).obj (L k).obj x).trans <|
          (TensorProduct.congr (sheafEvenTensorStalkEquiv L x k)
            (LinearEquiv.refl (S.presheaf.stalk x) _)).trans (castFromOfR hT)
    else
      have hS : (sheafEvenTensor L (k + 1)).obj = (sheafEvenTensor L k).obj := by
        dsimp only [sheafEvenTensor]; simp only [hk, ↓reduceIte]
      have hT : evenTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) k =
          evenTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) (k + 1) := by
        dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
      (stalkCastEquiv x hS).trans <| (sheafEvenTensorStalkEquiv L x k).trans (castModR hT)

/-- Stalk equivalence `(sheafOddTensor L n)_x ≃ₗ oddTensor 𝒪_{S,x} (fun k ↦ (L k)_x) n`. -/
def sheafOddTensorStalkEquiv (L : ℕ → InvertibleSheaf S) (x : S) :
    ∀ n, (sheafOddTensor L n).obj.presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      oddTensor (S.presheaf.stalk x) (fun k ↦ (L k).obj.presheaf.stalk x) n
  | 0 => unitStalkEquiv S x
  | k + 1 =>
    if hk : Odd k then
      have hS : (sheafOddTensor L (k + 1)).obj = (sheafOddTensor L k).obj ⊗ (L k).obj := by
        dsimp only [sheafOddTensor]; simp only [hk, ↓reduceIte]; rfl
      have hT : ModuleCat.of (S.presheaf.stalk x)
            (oddTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) k ⊗[S.presheaf.stalk x]
              (L k).obj.presheaf.stalk x) =
          oddTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) (k + 1) := by
        dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      (stalkCastEquiv x hS).trans <|
        (tensorStalkEquiv (sheafOddTensor L k).obj (L k).obj x).trans <|
          (TensorProduct.congr (sheafOddTensorStalkEquiv L x k)
            (LinearEquiv.refl (S.presheaf.stalk x) _)).trans (castFromOfR hT)
    else
      have hS : (sheafOddTensor L (k + 1)).obj = (sheafOddTensor L k).obj := by
        dsimp only [sheafOddTensor]; simp only [hk, ↓reduceIte]
      have hT : oddTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) k =
          oddTensor (S.presheaf.stalk x) (fun j ↦ (L j).obj.presheaf.stalk x) (k + 1) := by
        dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
      (stalkCastEquiv x hS).trans <| (sheafOddTensorStalkEquiv L x k).trans (castModR hT)

private lemma stalkToGeneric_eq_cast {M₁ M₂ : S.Modules} (h : M₁ = M₂) (y : S)
    (v : M₁.presheaf.stalk y) :
    stalkToGeneric M₂ y (stalkCastEquiv y h v) =
      stalkCastEquiv (genericPoint S) h (stalkToGeneric M₁ y v) := by
  subst h; rfl

omit [IsIntegral S] in
private lemma stalkCastEquiv_symm {M₁ M₂ : S.Modules} (x : S) (h : M₁ = M₂) :
    (stalkCastEquiv x h).symm = stalkCastEquiv x h.symm := by
  subst h; rfl

omit [IsIntegral S] in
private lemma stalkCastEquiv_cancel {M₁ M₂ : S.Modules} (x : S) (h : M₁ = M₂)
    (z : M₂.presheaf.stalk x) :
    stalkCastEquiv x h (stalkCastEquiv x h.symm z) = z := by
  subst h; rfl

lemma sheafEvenTensorStalkEquiv_stalkToGeneric (L : ℕ → InvertibleSheaf S) (y : S)
    (v : ∀ k, (L k).obj.presheaf.stalk y) (n : ℕ) :
    sheafEvenTensorStalkEquiv L (genericPoint S) n
        (stalkToGeneric (sheafEvenTensor L n).obj y
          ((sheafEvenTensorStalkEquiv L y n).symm (evenTensorVec (S.presheaf.stalk y) v n))) =
      evenTensorVec S.functionField (fun k ↦ stalkToGeneric (L k).obj y (v k)) n := by
  induction n with
  | zero =>
    dsimp only [sheafEvenTensorStalkEquiv, evenTensorVec]
    exact (unitStalkEquiv_stalkToGeneric y 1).trans (map_one _)
  | succ k ih =>
    dsimp only [sheafEvenTensorStalkEquiv]
    by_cases hk : Even k
    · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk),
        evenTensorVec_succ_even v hk, evenTensorVec_succ_even _ hk]
      simp only [LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
        LinearEquiv.refl_apply]
      have hS : (sheafEvenTensor L (k + 1)).obj = (sheafEvenTensor L k).obj ⊗ (L k).obj := by
        dsimp only [sheafEvenTensor]; simp only [hk, ↓reduceIte]; rfl
      rw [stalkCastEquiv_symm y hS, stalkToGeneric_eq_cast hS.symm,
        stalkCastEquiv_cancel (genericPoint S) hS, tensorStalkEquivMonoidal_stalkToGeneric,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih]
    · rw [dite_eq_right_of_eq_false (eq_false hk), dite_eq_right_of_eq_false (eq_false hk),
        evenTensorVec_succ_not_even v hk, evenTensorVec_succ_not_even _ hk]
      simp only [LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      have hS : (sheafEvenTensor L (k + 1)).obj = (sheafEvenTensor L k).obj := by
        dsimp only [sheafEvenTensor]; simp only [hk, ↓reduceIte]
      rw [stalkCastEquiv_symm y hS, stalkToGeneric_eq_cast hS.symm,
        stalkCastEquiv_cancel (genericPoint S) hS, ih]

lemma sheafOddTensorStalkEquiv_stalkToGeneric (L : ℕ → InvertibleSheaf S) (y : S)
    (v : ∀ k, (L k).obj.presheaf.stalk y) (n : ℕ) :
    sheafOddTensorStalkEquiv L (genericPoint S) n
        (stalkToGeneric (sheafOddTensor L n).obj y
          ((sheafOddTensorStalkEquiv L y n).symm (oddTensorVec (S.presheaf.stalk y) v n))) =
      oddTensorVec S.functionField (fun k ↦ stalkToGeneric (L k).obj y (v k)) n := by
  induction n with
  | zero =>
    dsimp only [sheafOddTensorStalkEquiv, oddTensorVec]
    exact (unitStalkEquiv_stalkToGeneric y 1).trans (map_one _)
  | succ k ih =>
    dsimp only [sheafOddTensorStalkEquiv]
    by_cases hk : Odd k
    · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk),
        oddTensorVec_succ_odd v hk, oddTensorVec_succ_odd _ hk]
      simp only [LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        TensorProduct.congr_symm, TensorProduct.congr_tmul, LinearEquiv.refl_symm,
        LinearEquiv.refl_apply]
      have hS : (sheafOddTensor L (k + 1)).obj = (sheafOddTensor L k).obj ⊗ (L k).obj := by
        dsimp only [sheafOddTensor]; simp only [hk, ↓reduceIte]; rfl
      rw [stalkCastEquiv_symm y hS, stalkToGeneric_eq_cast hS.symm,
        stalkCastEquiv_cancel (genericPoint S) hS, tensorStalkEquivMonoidal_stalkToGeneric,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih]
    · rw [dite_eq_right_of_eq_false (eq_false hk), dite_eq_right_of_eq_false (eq_false hk),
        oddTensorVec_succ_not_odd v hk, oddTensorVec_succ_not_odd _ hk]
      simp only [LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      have hS : (sheafOddTensor L (k + 1)).obj = (sheafOddTensor L k).obj := by
        dsimp only [sheafOddTensor]; simp only [hk, ↓reduceIte]
      rw [stalkCastEquiv_symm y hS, stalkToGeneric_eq_cast hS.symm,
        stalkCastEquiv_cancel (genericPoint S) hS, ih]

end StalkCompat

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
