module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Helper 1 for `ComplexConstruction`

Defines the total tensor product of `ℕ`-indexed chain complexes (`tensorChainComplex`),
functoriality (`tensorChainComplexMap`), vanishing above top degree (`tensorChainComplex_vanish_of_gt`),
and degree-0 identification (`tensorDeg0MulEquiv`, `tensorDeg0MulEquiv_map`, `tensorDeg0MulEquiv_range`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper

section TensorComplex

variable (R : Type) [CommRing R]

def tensorChainObj (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) : ModuleCat.{0} R :=
  ModuleCat.of R (∀ p : Fin (n + 1), P.X p.1 ⊗[R] Q.X (n - p.1))

def tensorChainDiff (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    tensorChainObj R P Q (n + 1) ⟶ tensorChainObj R P Q n :=
  ModuleCat.ofHom <| LinearMap.pi fun p : Fin (n + 1) ↦
    let term1 : (P.X (p.1 + 1) ⊗[R] Q.X (n - p.1)) →ₗ[R] (P.X p.1 ⊗[R] Q.X (n - p.1)) :=
      TensorProduct.map (P.d (p.1 + 1) p.1).hom LinearMap.id
    let pSucc : Fin (n + 2) := ⟨p.1 + 1, by omega⟩
    let eq1 : n + 1 - pSucc.1 = n - p.1 := by dsimp [pSucc]; omega
    let cast1 : P.X pSucc.1 ⊗[R] Q.X (n + 1 - pSucc.1) →ₗ[R] P.X (p.1 + 1) ⊗[R] Q.X (n - p.1) :=
      TensorProduct.map LinearMap.id (eq1 ▸ LinearMap.id)
    let pCast : Fin (n + 2) := ⟨p.1, by omega⟩
    let eq2 : n + 1 - pCast.1 = (n - p.1) + 1 := by dsimp [pCast]; omega
    let cast2 : P.X pCast.1 ⊗[R] Q.X (n + 1 - pCast.1) →ₗ[R]
        P.X p.1 ⊗[R] Q.X ((n - p.1) + 1) :=
      TensorProduct.map LinearMap.id (eq2 ▸ LinearMap.id)
    let term2 : (P.X p.1 ⊗[R] Q.X ((n - p.1) + 1)) →ₗ[R] (P.X p.1 ⊗[R] Q.X (n - p.1)) :=
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id (Q.d ((n - p.1) + 1) (n - p.1)).hom
    (term1.comp cast1).comp (LinearMap.proj pSucc) +
      (term2.comp cast2).comp (LinearMap.proj pCast)

def qCast (M : ℕ → ModuleCat.{0} R) {a b : ℕ} (h : a = b) : M a →ₗ[R] M b :=
  h ▸ (LinearMap.id : M a →ₗ[R] M a)

lemma qCast_d_comp_d (Q : ChainComplex (ModuleCat.{0} R) ℕ) {a b k : ℕ}
    (ha : a = b + 1) (hb : b = k + 1) :
    ((Q.d (k + 1) k).hom.comp (qCast R Q.X hb)).comp
      ((Q.d (b + 1) b).hom.comp (qCast R Q.X ha)) = 0 := by
  subst ha; subst hb
  rw [qCast, LinearMap.comp_id, ← LinearMap.comp_assoc, ← ModuleCat.hom_comp]
  simpa only [qCast, LinearMap.id_comp, ModuleCat.hom_zero, LinearMap.zero_comp] using
    congrArg (fun h ↦ h.hom.comp LinearMap.id) (Q.d_comp_d (k + 2) (k + 1) k)

lemma qCast_d_comm_left (Q : ChainComplex (ModuleCat.{0} R) ℕ) {a b k : ℕ}
    (h1 : b = k) (h2 : a = k + 1) (h3 : a = b + 1) :
    (qCast R Q.X h1).comp ((Q.d (b + 1) b).hom.comp (qCast R Q.X h3)) =
      (Q.d (k + 1) k).hom.comp (qCast R Q.X h2) := by
  subst h1; subst h2; rfl

lemma qCast_d_comm_right (Q : ChainComplex (ModuleCat.{0} R) ℕ) {a b k : ℕ}
    (h1 : b = k + 1) (h2 : a = k + 1) (h3 : a = b) :
    ((Q.d (k + 1) k).hom.comp (qCast R Q.X h1)).comp (qCast R Q.X h3) =
      (Q.d (k + 1) k).hom.comp (qCast R Q.X h2) := by
  subst h1; subst h2; rfl

lemma tensorChainDiff_apply (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : tensorChainObj R P Q (n + 1)) (p : Fin (n + 1)) :
    ((tensorChainDiff R P Q n).hom x) p =
      TensorProduct.map (P.d (p.1 + 1) p.1).hom
        (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
        (x ⟨p.1 + 1, by omega⟩) +
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n - p.1) + 1) (n - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
        (x ⟨p.1, by omega⟩) := by
  have hx : ((tensorChainDiff R P Q n).hom x) p =
      (TensorProduct.map (P.d (p.1 + 1) p.1).hom LinearMap.id)
        ((TensorProduct.map LinearMap.id (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1)))
          (x ⟨p.1 + 1, by omega⟩)) +
      ((-1 : R) ^ p.1) • (TensorProduct.map LinearMap.id (Q.d ((n - p.1) + 1) (n - p.1)).hom)
        ((TensorProduct.map LinearMap.id (qCast R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
          (x ⟨p.1, by omega⟩)) := rfl
  rw [hx, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

theorem tensorChainDiff_comp (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    tensorChainDiff R P Q (n + 1) ≫ tensorChainDiff R P Q n = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun p ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [tensorChainDiff_apply R P Q n _ p,
    tensorChainDiff_apply R P Q (n + 1) x ⟨p.1 + 1, by omega⟩,
    tensorChainDiff_apply R P Q (n + 1) x ⟨p.1, by omega⟩,
    map_add, map_add, map_smul, map_smul, smul_add]
  have h1 : TensorProduct.map (P.d (p.1 + 1) p.1).hom
      (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
      (TensorProduct.map (P.d (p.1 + 2) (p.1 + 1)).hom
        (qCast R Q.X (by omega : n + 2 - (p.1 + 2) = n + 1 - (p.1 + 1)))
        (x ⟨p.1 + 2, by omega⟩)) = 0 := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← ModuleCat.hom_comp,
      P.d_comp_d (p.1 + 2) (p.1 + 1) p.1, ModuleCat.hom_zero, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  have h2 : TensorProduct.map LinearMap.id
      ((Q.d (n - p.1 + 1) (n - p.1)).hom.comp (qCast R Q.X (by omega : n + 1 - p.1 = n - p.1 + 1)))
      (TensorProduct.map LinearMap.id
        ((Q.d (n + 1 - p.1 + 1) (n + 1 - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 2 - p.1 = n + 1 - p.1 + 1)))
        (x ⟨p.1, by omega⟩)) = 0 := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
      qCast_d_comp_d R Q (by omega) (by omega), TensorProduct.map_zero_right, LinearMap.zero_apply]
  have hcross1 : TensorProduct.map (P.d (p.1 + 1) p.1).hom
      (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
      (TensorProduct.map LinearMap.id
        ((Q.d (n + 1 - (p.1 + 1) + 1) (n + 1 - (p.1 + 1))).hom.comp
          (qCast R Q.X (by omega : n + 2 - (p.1 + 1) = n + 1 - (p.1 + 1) + 1)))
        (x ⟨p.1 + 1, by omega⟩)) =
      TensorProduct.map (P.d (p.1 + 1) p.1).hom
        ((Q.d (n - p.1 + 1) (n - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 2 - (p.1 + 1) = n - p.1 + 1)))
        (x ⟨p.1 + 1, by omega⟩) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      qCast_d_comm_left R Q (by omega) (by omega) (by omega)]
  have hcross2 : TensorProduct.map LinearMap.id
      ((Q.d (n - p.1 + 1) (n - p.1)).hom.comp (qCast R Q.X (by omega : n + 1 - p.1 = n - p.1 + 1)))
      (TensorProduct.map (P.d (p.1 + 1) p.1).hom
        (qCast R Q.X (by omega : n + 2 - (p.1 + 1) = n + 1 - p.1))
        (x ⟨p.1 + 1, by omega⟩)) =
      TensorProduct.map (P.d (p.1 + 1) p.1).hom
        ((Q.d (n - p.1 + 1) (n - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 2 - (p.1 + 1) = n - p.1 + 1)))
        (x ⟨p.1 + 1, by omega⟩) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp,
      qCast_d_comm_right R Q (by omega) (by omega) (by omega)]
  dsimp only [Fin.val_mk] at h1 h2 hcross1 hcross2 ⊢
  rw [h1, smul_smul, h2, smul_zero, zero_add, add_zero, hcross1, hcross2, ← add_smul,
    show (-1 : R) ^ (p.1 + 1) + (-1 : R) ^ p.1 = 0 by ring, zero_smul]
  rfl

def tensorChainComplex (P Q : ChainComplex (ModuleCat.{0} R) ℕ) : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (tensorChainObj R P Q) (tensorChainDiff R P Q) (tensorChainDiff_comp R P Q)

lemma qCast_hom_comm {Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ} (g : Q₁ ⟶ Q₂)
    {a b : ℕ} (h : a = b) :
    (g.f b).hom.comp (qCast R Q₁.X h) = (qCast R Q₂.X h).comp (g.f a).hom := by
  subst h; rfl

lemma qCast_d_hom_comm {Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ} (g : Q₁ ⟶ Q₂)
    {a k : ℕ} (h : a = k + 1) :
    (g.f k).hom.comp ((Q₁.d (k + 1) k).hom.comp (qCast R Q₁.X h)) =
      ((Q₂.d (k + 1) k).hom.comp (qCast R Q₂.X h)).comp (g.f a).hom := by
  subst h; simpa only [qCast, LinearMap.comp_id, ← ModuleCat.hom_comp] using
    (congrArg ModuleCat.Hom.hom (g.comm (k + 1) k)).symm

theorem tensorChainMap_comm {P₁ P₂ Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) (n : ℕ) :
    let m : ∀ k, tensorChainObj R P₁ Q₁ k ⟶ tensorChainObj R P₂ Q₂ k := fun k ↦
      ModuleCat.ofHom <| LinearMap.pi fun p : Fin (k + 1) ↦
        (TensorProduct.map (f.f p.1).hom (g.f (k - p.1)).hom).comp (LinearMap.proj p)
    tensorChainDiff R P₁ Q₁ n ≫ m n = m (n + 1) ≫ tensorChainDiff R P₂ Q₂ n := by
  intro m
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ funext fun p ↦ ?_
  have hm : ∀ k (z : tensorChainObj R P₁ Q₁ k) (q : Fin (k + 1)),
      ((m k).hom z) q = TensorProduct.map (f.f q.1).hom (g.f (k - q.1)).hom (z q) :=
    fun _ _ _ ↦ rfl
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    hm n _ p, tensorChainDiff_apply R P₁ Q₁ n x p, tensorChainDiff_apply R P₂ Q₂ n _ p,
    hm (n + 1) x ⟨p.1 + 1, by omega⟩, hm (n + 1) x ⟨p.1, by omega⟩, map_add, map_smul]
  dsimp only [Fin.val_mk]
  congr 1
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, ← ModuleCat.hom_comp, ← f.comm (p.1 + 1) p.1, ModuleCat.hom_comp,
      qCast_hom_comm R g (by omega : n + 1 - (p.1 + 1) = n - p.1)]
  · congr 1
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
      qCast_d_hom_comm R g (by omega : n + 1 - p.1 = n - p.1 + 1)]

def tensorChainComplexMap {P₁ P₂ Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) :
    tensorChainComplex R P₁ Q₁ ⟶ tensorChainComplex R P₂ Q₂ :=
  ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom <| LinearMap.pi fun p : Fin (k + 1) ↦
      (TensorProduct.map (f.f p.1).hom (g.f (k - p.1)).hom).comp (LinearMap.proj p))
    (fun n ↦ by simpa [tensorChainComplex] using (tensorChainMap_comm R f g n).symm)

def unitChainComplex : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun | 0 => ModuleCat.of R R | _ + 1 => ModuleCat.of R PUnit)
    (fun _ ↦ 0) (fun _ ↦ by simp)

lemma tensor_subsingleton_of_left {R : Type} [CommRing R] {A B : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Subsingleton A] :
    Subsingleton (A ⊗[R] B) := by
  refine ⟨fun x y ↦ ?_⟩
  have hz : ∀ z : A ⊗[R] B, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add _ _ hx hy => rw [hx, hy, add_zero]
  exact (hz x).trans (hz y).symm

lemma tensor_subsingleton_of_right {R : Type} [CommRing R] {A B : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Subsingleton B] :
    Subsingleton (A ⊗[R] B) := by
  refine ⟨fun x y ↦ ?_⟩
  have hz : ∀ z : A ⊗[R] B, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [hx, hy, add_zero]
  exact (hz x).trans (hz y).symm

lemma tensorChainComplex_vanish_of_gt {R : Type} [CommRing R]
    {P Q : ChainComplex (ModuleCat.{0} R) ℕ} {NP NQ : ℕ}
    (hP : ∀ q, NP < q → Subsingleton (P.X q)) (hQ : ∀ q, NQ < q → Subsingleton (Q.X q)) :
    ∀ q, NP + NQ < q → Subsingleton ((tensorChainComplex R P Q).X q) := fun q hq ↦ by
  change Subsingleton (∀ p : Fin (q + 1), P.X p.1 ⊗[R] Q.X (q - p.1))
  have : ∀ p : Fin (q + 1), Subsingleton (P.X p.1 ⊗[R] Q.X (q - p.1)) := fun p ↦ by
    by_cases hp : NP < p.1
    · have := hP p.1 hp; exact tensor_subsingleton_of_left
    · have := hQ (q - p.1) (by omega); exact tensor_subsingleton_of_right
  exact Pi.instSubsingleton

def tensorDeg0MulEquiv (R : Type) [CommRing R]
    {P Q : ChainComplex (ModuleCat.{0} R) ℕ}
    (eP : P.X 0 ≃ₗ[R] R) (eQ : Q.X 0 ≃ₗ[R] R) :
    (tensorChainComplex R P Q).X 0 ≃ₗ[R] R :=
  ({ toFun := fun x ↦ x 0
     invFun := fun z p ↦ Fin.eq_zero p ▸ z
     left_inv := fun x ↦ funext fun i ↦ by cases Fin.eq_zero i; rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
      (tensorChainComplex R P Q).X 0 ≃ₗ[R] P.X 0 ⊗[R] Q.X 0).trans
    ((TensorProduct.congr eP eQ).trans (TensorProduct.lid R R))

lemma tensorDeg0MulEquiv_map {R : Type} [CommRing R]
    {P₁ P₂ Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ} (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂)
    (eP₁ : P₁.X 0 ≃ₗ[R] R) (eP₂ : P₂.X 0 ≃ₗ[R] R) (hf : ∀ x, eP₂ ((f.f 0).hom x) = eP₁ x)
    (eQ₁ : Q₁.X 0 ≃ₗ[R] R) (eQ₂ : Q₂.X 0 ≃ₗ[R] R) (hg : ∀ y, eQ₂ ((g.f 0).hom y) = eQ₁ y)
    (z : (tensorChainComplex R P₁ Q₁).X 0) :
    tensorDeg0MulEquiv R eP₂ eQ₂ (((tensorChainComplexMap R f g).f 0).hom z) =
      tensorDeg0MulEquiv R eP₁ eQ₁ z := by
  have hz0 : (((tensorChainComplexMap R f g).f 0).hom z) 0 =
      TensorProduct.map (f.f 0).hom (g.f 0).hom (z 0) := rfl
  dsimp only [tensorDeg0MulEquiv, LinearEquiv.trans_apply]
  change TensorProduct.lid R R (TensorProduct.congr eP₂ eQ₂
      ((((tensorChainComplexMap R f g).f 0).hom z) 0)) =
    TensorProduct.lid R R (TensorProduct.congr eP₁ eQ₁ (z 0))
  rw [hz0]
  induction z 0 using TensorProduct.inductionOn with
  | tmul a b => simp [hf, hg]
  | add _ _ hx hy => simp only [map_add, hx, hy]

lemma tensorDeg0MulEquiv_range {R : Type} [CommRing R]
    {P Q : ChainComplex (ModuleCat.{0} R) ℕ}
    (eP : P.X 0 ≃ₗ[R] R) (eQ : Q.X 0 ≃ₗ[R] R) :
    LinearMap.range ((tensorDeg0MulEquiv R eP eQ).toLinearMap.comp
      ((tensorChainComplex R P Q).d 1 0).hom) =
      LinearMap.range (eP.toLinearMap.comp (P.d 1 0).hom) ⊔
        LinearMap.range (eQ.toLinearMap.comp (Q.d 1 0).hom) := by
  have hd : ∀ (x : (tensorChainComplex R P Q).X 1),
      ((tensorDeg0MulEquiv R eP eQ).toLinearMap.comp ((tensorChainComplex R P Q).d 1 0).hom) x =
        TensorProduct.lid R R (TensorProduct.map (eP.toLinearMap.comp (P.d 1 0).hom)
          eQ.toLinearMap (x 1)) +
        TensorProduct.lid R R (TensorProduct.map eP.toLinearMap
          (eQ.toLinearMap.comp (Q.d 1 0).hom) (x 0)) := fun x ↦ by
    have h0 := tensorChainDiff_apply R P Q 0 x 0
    have hx1 : x ⟨0 + 1, by omega⟩ = x 1 := rfl
    have hx0 : x ⟨0, by omega⟩ = x 0 := rfl
    change TensorProduct.lid R R (TensorProduct.map eP.toLinearMap eQ.toLinearMap
        (((tensorChainDiff R P Q 0).hom x) 0)) = _
    rw [h0]
    simp only [Fin.val_zero, pow_zero, one_smul, map_add, qCast]
    rw [hx1, hx0, ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp]
    simp only [LinearMap.comp_id]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    rw [hd x]
    refine add_mem (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
    · induction x 1 using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.lid_tmul,
          smul_eq_mul]
        rw [mul_comm]; exact Ideal.mul_mem_left _ _ ⟨a, rfl⟩
      | add _ _ hx hy => simp only [map_add]; exact add_mem hx hy
    · induction x 0 using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.lid_tmul,
          smul_eq_mul]
        exact Ideal.mul_mem_left _ _ ⟨b, rfl⟩
      | add _ _ hx hy => simp only [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, rfl⟩
    let x1 : (tensorChainComplex R P Q).X 1 :=
      (Pi.single (1 : Fin 2) (a ⊗ₜ[R] eQ.symm 1) : ∀ p : Fin 2, P.X p.1 ⊗[R] Q.X (1 - p.1))
    refine ⟨x1, ?_⟩
    rw [hd x1]; simp [x1, Pi.single_eq_same, Pi.single_eq_of_ne]
  · rintro _ ⟨b, rfl⟩
    let x0 : (tensorChainComplex R P Q).X 1 :=
      (Pi.single (0 : Fin 2) (eP.symm 1 ⊗ₜ[R] b) : ∀ p : Fin 2, P.X p.1 ⊗[R] Q.X (1 - p.1))
    refine ⟨x0, ?_⟩
    rw [hd x0]; simp [x0, Pi.single_eq_same, Pi.single_eq_of_ne]

end TensorComplex

end Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper
