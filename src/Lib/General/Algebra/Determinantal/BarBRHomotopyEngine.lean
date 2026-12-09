module

public import Lib.General.Algebra.Determinantal.BuchsbaumRimComplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Graded `Λ(R²)` Algebra and Realization Engine for `BarBRComparison`

Defines the 4-dimensional graded exterior algebra `Ext2 R ≃ Λ(R²)` together with graded right-`Ext2`
module homomorphisms `HomGr R wI wJ` and their realization functor `realize φ` acting on `⋀^• F`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

universe u

section Ext2Algebra

variable {R : Type u} [CommRing R]

/-- Concrete 4-coordinate model of the graded exterior algebra `Λ_R(e₀, e₁)`. -/
structure Ext2 (R : Type u) where
  c0 : R
  c10 : R
  c11 : R
  c2 : R

@[ext]
theorem Ext2.ext {R : Type u} {a b : Ext2 R} (h0 : a.c0 = b.c0) (h10 : a.c10 = b.c10)
    (h11 : a.c11 = b.c11) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; congr

instance : AddCommGroup (Ext2 R) where
  zero := ⟨0, 0, 0, 0⟩
  add a b := ⟨a.c0 + b.c0, a.c10 + b.c10, a.c11 + b.c11, a.c2 + b.c2⟩
  neg a := ⟨-a.c0, -a.c10, -a.c11, -a.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c10 - b.c10, a.c11 - b.c11, a.c2 - b.c2⟩
  nsmul n a := ⟨n • a.c0, n • a.c10, n • a.c11, n • a.c2⟩
  zsmul z a := ⟨z • a.c0, z • a.c10, z • a.c11, z • a.c2⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _

def Ext2.mul (a b : Ext2 R) : Ext2 R :=
  ⟨a.c0 * b.c0, a.c0 * b.c10 + a.c10 * b.c0, a.c0 * b.c11 + a.c11 * b.c0,
    a.c0 * b.c2 + a.c2 * b.c0 + a.c10 * b.c11 - a.c11 * b.c10⟩

@[simp] lemma Ext2.c0_zero : (0 : Ext2 R).c0 = 0 := rfl
@[simp] lemma Ext2.c10_zero : (0 : Ext2 R).c10 = 0 := rfl
@[simp] lemma Ext2.c11_zero : (0 : Ext2 R).c11 = 0 := rfl
@[simp] lemma Ext2.c2_zero : (0 : Ext2 R).c2 = 0 := rfl
@[simp] lemma Ext2.c0_add (a b : Ext2 R) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma Ext2.c10_add (a b : Ext2 R) : (a + b).c10 = a.c10 + b.c10 := rfl
@[simp] lemma Ext2.c11_add (a b : Ext2 R) : (a + b).c11 = a.c11 + b.c11 := rfl
@[simp] lemma Ext2.c2_add (a b : Ext2 R) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma Ext2.c0_sub (a b : Ext2 R) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma Ext2.c10_sub (a b : Ext2 R) : (a - b).c10 = a.c10 - b.c10 := rfl
@[simp] lemma Ext2.c11_sub (a b : Ext2 R) : (a - b).c11 = a.c11 - b.c11 := rfl
@[simp] lemma Ext2.c2_sub (a b : Ext2 R) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma Ext2.c0_neg (a : Ext2 R) : (-a).c0 = -a.c0 := rfl
@[simp] lemma Ext2.c10_neg (a : Ext2 R) : (-a).c10 = -a.c10 := rfl
@[simp] lemma Ext2.c11_neg (a : Ext2 R) : (-a).c11 = -a.c11 := rfl
@[simp] lemma Ext2.c2_neg (a : Ext2 R) : (-a).c2 = -a.c2 := rfl

lemma Ext2.mul_left_distrib (a b c : Ext2 R) :
    Ext2.mul a (b + c) = Ext2.mul a b + Ext2.mul a c := by ext <;> simp [Ext2.mul] <;> ring
lemma Ext2.mul_right_distrib (a b c : Ext2 R) :
    Ext2.mul (a + b) c = Ext2.mul a c + Ext2.mul b c := by ext <;> simp [Ext2.mul] <;> ring
lemma Ext2.zero_mul_aux (a : Ext2 R) : Ext2.mul 0 a = 0 := by ext <;> simp [Ext2.mul]
lemma Ext2.mul_zero_aux (a : Ext2 R) : Ext2.mul a 0 = 0 := by ext <;> simp [Ext2.mul]
lemma Ext2.mul_assoc_aux (a b c : Ext2 R) :
    Ext2.mul (Ext2.mul a b) c = Ext2.mul a (Ext2.mul b c) := by ext <;> simp [Ext2.mul] <;> ring
lemma Ext2.one_mul_aux (a : Ext2 R) : Ext2.mul ⟨1, 0, 0, 0⟩ a = a := by ext <;> simp [Ext2.mul]
lemma Ext2.mul_one_aux (a : Ext2 R) : Ext2.mul a ⟨1, 0, 0, 0⟩ = a := by ext <;> simp [Ext2.mul]

instance : Ring (Ext2 R) where
  one := ⟨1, 0, 0, 0⟩
  mul := Ext2.mul
  left_distrib := Ext2.mul_left_distrib
  right_distrib := Ext2.mul_right_distrib
  zero_mul := Ext2.zero_mul_aux
  mul_zero := Ext2.mul_zero_aux
  mul_assoc := Ext2.mul_assoc_aux
  one_mul := Ext2.one_mul_aux
  mul_one := Ext2.mul_one_aux

instance : Module R (Ext2 R) where
  smul r a := ⟨r * a.c0, r * a.c10, r * a.c11, r * a.c2⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

@[simp] lemma Ext2.c0_one : (1 : Ext2 R).c0 = 1 := rfl
@[simp] lemma Ext2.c10_one : (1 : Ext2 R).c10 = 0 := rfl
@[simp] lemma Ext2.c11_one : (1 : Ext2 R).c11 = 0 := rfl
@[simp] lemma Ext2.c2_one : (1 : Ext2 R).c2 = 0 := rfl
@[simp] lemma Ext2.c0_mul (a b : Ext2 R) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma Ext2.c10_mul (a b : Ext2 R) : (a * b).c10 = a.c0 * b.c10 + a.c10 * b.c0 := rfl
@[simp] lemma Ext2.c11_mul (a b : Ext2 R) : (a * b).c11 = a.c0 * b.c11 + a.c11 * b.c0 := rfl
@[simp] lemma Ext2.c2_mul (a b : Ext2 R) :
    (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 + a.c10 * b.c11 - a.c11 * b.c10 := rfl
@[simp] lemma Ext2.c0_smul (r : R) (a : Ext2 R) : (r • a).c0 = r * a.c0 := rfl
@[simp] lemma Ext2.c10_smul (r : R) (a : Ext2 R) : (r • a).c10 = r * a.c10 := rfl
@[simp] lemma Ext2.c11_smul (r : R) (a : Ext2 R) : (r • a).c11 = r * a.c11 := rfl
@[simp] lemma Ext2.c2_smul (r : R) (a : Ext2 R) : (r • a).c2 = r * a.c2 := rfl

lemma Ext2.c0_sum {ι : Type*} (s : Finset ι) (f : ι → Ext2 R) : (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 := by
  classical induction s using Finset.induction_on with | empty => rfl | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]
lemma Ext2.c10_sum {ι : Type*} (s : Finset ι) (f : ι → Ext2 R) : (∑ i ∈ s, f i).c10 = ∑ i ∈ s, (f i).c10 := by
  classical induction s using Finset.induction_on with | empty => rfl | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]
lemma Ext2.c11_sum {ι : Type*} (s : Finset ι) (f : ι → Ext2 R) : (∑ i ∈ s, f i).c11 = ∑ i ∈ s, (f i).c11 := by
  classical induction s using Finset.induction_on with | empty => rfl | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]
lemma Ext2.c2_sum {ι : Type*} (s : Finset ι) (f : ι → Ext2 R) : (∑ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 := by
  classical induction s using Finset.induction_on with | empty => rfl | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]
lemma Ext2.smul_mul (r : R) (a b : Ext2 R) : (r • a) * b = r • (a * b) := by ext <;> simp <;> ring
lemma Ext2.mul_smul (r : R) (a b : Ext2 R) : a * (r • b) = r • (a * b) := by ext <;> simp <;> ring
def Ext2.e0 : Ext2 R := ⟨0, 1, 0, 0⟩
def Ext2.e1 : Ext2 R := ⟨0, 0, 1, 0⟩
def Ext2.eω : Ext2 R := ⟨0, 0, 0, 1⟩
def Ext2.IsDeg : ℕ → Ext2 R → Prop
  | 0, a => a.c10 = 0 ∧ a.c11 = 0 ∧ a.c2 = 0
  | 1, a => a.c0 = 0 ∧ a.c2 = 0
  | 2, a => a.c0 = 0 ∧ a.c10 = 0 ∧ a.c11 = 0
  | _ + 3, a => a = 0
lemma Ext2.isDeg_zero (d : ℕ) : Ext2.IsDeg d (0 : Ext2 R) := by rcases d with _ | _ | _ | d <;> simp [Ext2.IsDeg]
lemma Ext2.isDeg_add {d : ℕ} {a b : Ext2 R} (ha : a.IsDeg d) (hb : b.IsDeg d) : (a + b).IsDeg d := by
  rcases d with _ | _ | _ | d <;> simp_all [Ext2.IsDeg]
lemma Ext2.isDeg_sub {d : ℕ} {a b : Ext2 R} (ha : a.IsDeg d) (hb : b.IsDeg d) : (a - b).IsDeg d := by
  rcases d with _ | _ | _ | d <;> simp_all [Ext2.IsDeg]
lemma Ext2.isDeg_smul {d : ℕ} (r : R) {a : Ext2 R} (ha : a.IsDeg d) : (r • a).IsDeg d := by
  rcases d with _ | _ | _ | d <;> simp_all [Ext2.IsDeg]
lemma Ext2.isDeg_sum {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → Ext2 R} (hf : ∀ i ∈ s, (f i).IsDeg d) :
    (∑ i ∈ s, f i).IsDeg d := by
  classical induction s using Finset.induction_on with
  | empty => simpa using Ext2.isDeg_zero d
  | insert _ _ ha ih => rw [Finset.sum_insert ha]; exact Ext2.isDeg_add (hf _ (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma Ext2.isDeg_mul {d₁ d₂ : ℕ} {a b : Ext2 R} (ha : a.IsDeg d₁) (hb : b.IsDeg d₂) : (a * b).IsDeg (d₁ + d₂) := by
  rcases d₁ with _ | _ | _ | d₁ <;> rcases d₂ with _ | _ | _ | d₂ <;> simp_all [Ext2.IsDeg]
  all_goals ext <;> simp_all

end Ext2Algebra

section Realization

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

noncomputable def ext2Act (φ : F →ₗ[R] (Fin 2 → R)) :
    ∀ (d k : ℕ), Ext2 R →ₗ[R] (⋀[R]^(k + d) F →ₗ[R] ⋀[R]^k F)
  | 0, k => { toFun := fun a => a.c0 • LinearMap.id
              map_add' := fun _ _ => add_smul _ _ _
              map_smul' := fun _ _ => mul_smul _ _ _ }
  | 1, k => { toFun := fun a => a.c10 • TauCeti.koszulDifferential (coord0 φ) k +
                a.c11 • TauCeti.koszulDifferential (coord1 φ) k
              map_add' := fun _ _ => by simp only [Ext2.c10_add, Ext2.c11_add, add_smul]; abel
              map_smul' := fun _ _ => by
                simp only [RingHom.id_apply, Ext2.c10_smul, Ext2.c11_smul, smul_add, mul_smul] }
  | 2, k => { toFun := fun a => a.c2 •
                (TauCeti.koszulDifferential (coord0 φ) k ∘ₗ TauCeti.koszulDifferential (coord1 φ) (k + 1))
              map_add' := fun _ _ => add_smul _ _ _
              map_smul' := fun _ _ => mul_smul _ _ _ }
  | _ + 3, _ => 0

lemma ext2Act_mul (φ : F →ₗ[R] (Fin 2 → R)) {d₁ d₂ k : ℕ} {a b : Ext2 R}
    (ha : a.IsDeg d₁) (hb : b.IsDeg d₂) (y : ⋀[R]^(k + d₁ + d₂) F) :
    ext2Act φ d₁ k a (ext2Act φ d₂ (k + d₁) b y) =
      ext2Act φ (d₁ + d₂) k (a * b) (extCast (add_assoc k d₁ d₂) y) := by
  have hanti (j : ℕ) (z : ⋀[R]^(j + 2) F) :
      TauCeti.koszulDifferential (coord1 φ) j (TauCeti.koszulDifferential (coord0 φ) (j + 1) z) =
        -TauCeti.koszulDifferential (coord0 φ) j (TauCeti.koszulDifferential (coord1 φ) (j + 1) z) := by
    have h := LinearMap.congr_fun (contractLeft1_comp_antisymm (coord0 φ) (coord1 φ) j) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  rcases d₁ with _ | _ | _ | d₁ <;> rcases d₂ with _ | _ | _ | d₂
  · dsimp [ext2Act, extCast]; simp [mul_smul]
  · dsimp [ext2Act, extCast]; simp [ha.1, ha.2.1, smul_add, mul_smul]
  · dsimp [ext2Act, extCast]; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, mul_smul]
  · simp [ext2Act]
  · dsimp [ext2Act, extCast]; simp [ha.1, hb.1, hb.2.1, smul_smul, mul_comm]
  · dsimp [ext2Act, extCast]
    simp only [ha.1, ha.2, hb.1, hb.2, mul_zero, zero_add, add_zero, map_add, map_smul,
      TauCeti.koszulDifferential_koszulDifferential, smul_zero, hanti, smul_neg, sub_smul, mul_smul]
    abel
  · dsimp [ext2Act]; simp only [map_smul, TauCeti.koszulDifferential_koszulDifferential, smul_zero, zero_add]
    rw [hanti, TauCeti.koszulDifferential_koszulDifferential, map_zero, neg_zero, smul_zero, smul_zero]
  · simp [ext2Act]
  · dsimp [ext2Act, extCast]; simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, smul_smul, mul_comm]
  · dsimp [ext2Act]; simp only [map_add, map_smul, TauCeti.koszulDifferential_koszulDifferential, smul_zero, add_zero]
    rw [hanti, map_neg, TauCeti.koszulDifferential_koszulDifferential, neg_zero, smul_zero, smul_zero]
  · dsimp [ext2Act]; simp only [map_smul]
    rw [show TauCeti.koszulDifferential (coord1 φ) (k + 1) (TauCeti.koszulDifferential (coord0 φ) (k + 2)
        (TauCeti.koszulDifferential (coord1 φ) (k + 3) y)) = 0 by
      rw [hanti, TauCeti.koszulDifferential_koszulDifferential, map_zero, neg_zero], map_zero, smul_zero, smul_zero]
  · simp [ext2Act]
  · simp [ext2Act]
  · simp [ext2Act]
  · simp [ext2Act]
  · simp [ext2Act]

def IsHomog {I : Type} (w : I → ℕ) (m : ℕ) (x : I → Ext2 R) : Prop :=
  ∀ i, if w i ≤ m then (x i).IsDeg (m - w i) else x i = 0

structure HomGr (R : Type u) [CommRing R] {I J : Type} (wI : I → ℕ) (wJ : J → ℕ) where
  mat : I → J → Ext2 R
  homog : ∀ i, IsHomog wJ (wI i) (mat i)

def HomGr.apply {I J : Type} [Fintype I] {wI : I → ℕ} {wJ : J → ℕ}
    (f : HomGr R wI wJ) (x : I → Ext2 R) : J → Ext2 R :=
  fun j => ∑ i, f.mat i j * x i

lemma HomGr.apply_homog {I J : Type} [Fintype I] {wI : I → ℕ} {wJ : J → ℕ}
    (f : HomGr R wI wJ) {m : ℕ} {x : I → Ext2 R} (hx : IsHomog wI m x) :
    IsHomog wJ m (f.apply x) := fun j => by
  split_ifs with hjm
  · refine Ext2.isDeg_sum _ fun i _ => ?_
    have h1 := f.homog i j; have h2 := hx i
    by_cases h1' : wJ j ≤ wI i
    · by_cases h2' : wI i ≤ m
      · simp only [h1', ↓reduceIte] at h1; simp only [h2', ↓reduceIte] at h2
        rw [show m - wJ j = (wI i - wJ j) + (m - wI i) by omega]
        exact Ext2.isDeg_mul h1 h2
      · simp only [h2', ↓reduceIte] at h2; rw [h2, mul_zero]; exact Ext2.isDeg_zero _
    · simp only [h1', ↓reduceIte] at h1; rw [h1, zero_mul]; exact Ext2.isDeg_zero _
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := f.homog i j; have h2 := hx i
    by_cases h1' : wJ j ≤ wI i
    · have h2' : ¬wI i ≤ m := by omega
      simp only [h2', ↓reduceIte] at h2; rw [h2, mul_zero]
    · simp only [h1', ↓reduceIte] at h1; rw [h1, zero_mul]

def HomGr.id {I : Type} [DecidableEq I] (w : I → ℕ) : HomGr R w w where
  mat i j := if i = j then 1 else 0
  homog i j := by
    by_cases h : i = j
    · subst h; simp [Ext2.IsDeg]
    · split_ifs <;> [simpa [h] using Ext2.isDeg_zero _; simp [h]]

def HomGr.zero {I J : Type} (wI : I → ℕ) (wJ : J → ℕ) : HomGr R wI wJ where
  mat _ _ := 0
  homog _ _ := by split_ifs <;> [exact Ext2.isDeg_zero _; rfl]

def HomGr.add {I J : Type} {wI : I → ℕ} {wJ : J → ℕ}
    (f g : HomGr R wI wJ) : HomGr R wI wJ where
  mat i j := f.mat i j + g.mat i j
  homog i j := by
    have hf := f.homog i j; have hg := g.homog i j
    split_ifs at hf hg ⊢ <;> [exact Ext2.isDeg_add hf hg; simp [hf, hg]]

def HomGr.sub {I J : Type} {wI : I → ℕ} {wJ : J → ℕ}
    (f g : HomGr R wI wJ) : HomGr R wI wJ where
  mat i j := f.mat i j - g.mat i j
  homog i j := by
    have hf := f.homog i j; have hg := g.homog i j
    split_ifs at hf hg ⊢ <;> [exact Ext2.isDeg_sub hf hg; simp [hf, hg]]

def HomGr.comp {I J K : Type} [Fintype J] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ}
    (g : HomGr R wJ wK) (f : HomGr R wI wJ) : HomGr R wI wK where
  mat i k := ∑ j, g.mat j k * f.mat i j
  homog i := g.apply_homog (f.homog i)

lemma HomGr.ext {I J : Type} {wI : I → ℕ} {wJ : J → ℕ} {f g : HomGr R wI wJ}
    (h : ∀ i j, f.mat i j = g.mat i j) : f = g := by
  cases f; cases g; congr; funext i j; exact h i j

lemma HomGr.apply_comp {I J K : Type} [Fintype I] [Fintype J]
    {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ}
    (g : HomGr R wJ wK) (f : HomGr R wI wJ) (x : I → Ext2 R) :
    (g.comp f).apply x = g.apply (f.apply x) := funext fun k => by
  simp only [HomGr.apply, HomGr.comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

noncomputable def realize (φ : F →ₗ[R] (Fin 2 → R)) {I J : Type} [Fintype I]
    {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) :
    (∀ i, ⋀[R]^(wI i + 2) F) →ₗ[R] (∀ j, ⋀[R]^(wJ j + 2) F) :=
  LinearMap.pi fun j => ∑ i : I,
    if h : wJ j ≤ wI i then
      (ext2Act φ (wI i - wJ j) (wJ j + 2) (f.mat i j)).comp
        ((extCast (by omega)).comp (LinearMap.proj i))
    else 0

lemma realize_apply (φ : F →ₗ[R] (Fin 2 → R)) {I J : Type} [Fintype I]
    {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) (x : ∀ i, ⋀[R]^(wI i + 2) F) (j : J) :
    realize φ f x j = ∑ i : I, if h : wJ j ≤ wI i then
      ext2Act φ (wI i - wJ j) (wJ j + 2) (f.mat i j) (extCast (by omega) (x i)) else 0 := by
  simp only [realize, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl

lemma ext2Act_one_zero (φ : F →ₗ[R] (Fin 2 → R)) {k d : ℕ} (hd : d = 0) (h : k = k + d)
    (x : ⋀[R]^k F) : ext2Act φ d k 1 (extCast h x) = x := by
  subst hd; simp [ext2Act, extCast]

lemma realize_id (φ : F →ₗ[R] (Fin 2 → R)) {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℕ) : realize φ (HomGr.id w) = LinearMap.id :=
  LinearMap.ext fun x => funext fun j => by
    rw [realize_apply, Finset.sum_eq_single j]
    · simp only [HomGr.id, ↓reduceIte, le_rfl, ↓reduceDIte]
      exact ext2Act_one_zero φ (Nat.sub_self _) _ (x j)
    · intro i _ hij; simp [HomGr.id, hij]
    · intro h; exact absurd (Finset.mem_univ j) h

lemma realize_zero (φ : F →ₗ[R] (Fin 2 → R)) {I J : Type} [Fintype I]
    (wI : I → ℕ) (wJ : J → ℕ) : realize φ (HomGr.zero wI wJ) = 0 :=
  LinearMap.ext fun x => funext fun j => by simp [realize_apply, HomGr.zero]

lemma realize_add (φ : F →ₗ[R] (Fin 2 → R)) {I J : Type} [Fintype I]
    {wI : I → ℕ} {wJ : J → ℕ} (f g : HomGr R wI wJ) :
    realize φ (f.add g) = realize φ f + realize φ g :=
  LinearMap.ext fun x => funext fun j => by
    simp only [realize_apply, HomGr.add, LinearMap.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp

lemma realize_sub (φ : F →ₗ[R] (Fin 2 → R)) {I J : Type} [Fintype I]
    {wI : I → ℕ} {wJ : J → ℕ} (f g : HomGr R wI wJ) :
    realize φ (f.sub g) = realize φ f - realize φ g :=
  LinearMap.ext fun x => funext fun j => by
    simp only [realize_apply, HomGr.sub, LinearMap.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp

private lemma extCast_trans_apply {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : ⋀[R]^a F) :
    extCast h2 (extCast h1 x) = extCast (h1.trans h2) x := by subst h1; subst h2; rfl

lemma realize_comp (φ : F →ₗ[R] (Fin 2 → R)) {I J K : Type} [Fintype I] [Fintype J]
    {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} (g : HomGr R wJ wK) (f : HomGr R wI wJ) :
    realize φ (g.comp f) = (realize φ g).comp (realize φ f) :=
  LinearMap.ext fun x => funext fun k => by
    simp only [LinearMap.comp_apply, realize_apply, HomGr.comp]
    conv_rhs =>
      arg 2; ext j
      rw [show (if h : wK k ≤ wJ j then
          ext2Act φ (wJ j - wK k) (wK k + 2) (g.mat j k) (extCast (by omega)
            (∑ i : I, if h' : wJ j ≤ wI i then
              ext2Act φ (wI i - wJ j) (wJ j + 2) (f.mat i j) (extCast (by omega) (x i)) else 0))
        else 0) = ∑ i : I, if h : wK k ≤ wJ j then if h' : wJ j ≤ wI i then
          ext2Act φ (wJ j - wK k) (wK k + 2) (g.mat j k) (extCast (by omega)
            (ext2Act φ (wI i - wJ j) (wJ j + 2) (f.mat i j) (extCast (by omega) (x i))))
        else 0 else 0 by
          split_ifs with h
          · rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
          · simp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hki : wK k ≤ wI i
    · simp only [hki, ↓reduceDIte, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hg := g.homog j k; have hf := f.homog i j
      by_cases hkj : wK k ≤ wJ j
      · by_cases hji : wJ j ≤ wI i
        · simp only [hkj, hji, ↓reduceDIte, ↓reduceIte] at hg hf ⊢
          have hstep : ext2Act φ (wJ j - wK k) (wK k + 2) (g.mat j k)
              (extCast (by omega) (ext2Act φ (wI i - wJ j) (wJ j + 2) (f.mat i j)
                (extCast (by omega) (x i)))) =
              ext2Act φ ((wJ j - wK k) + (wI i - wJ j)) (wK k + 2) (g.mat j k * f.mat i j)
                (extCast (by omega) (x i)) := by
            have hcast : ∀ {a b d : ℕ} (hab : a = b) (hbd : a + d = b + d) (u : Ext2 R)
                (z : ⋀[R]^(a + d) F),
                extCast hab (ext2Act φ d a u z) = ext2Act φ d b u (extCast hbd z) := by
              rintro a _ d rfl _ u z; rfl
            rw [hcast (show wJ j + 2 = wK k + 2 + (wJ j - wK k) by omega) (by omega),
              ext2Act_mul φ hg hf, extCast_trans_apply, extCast_trans_apply]
          rw [hstep]
          have hdeg : (wJ j - wK k) + (wI i - wJ j) = wI i - wK k := by omega
          have hsub : ∀ {a b : ℕ} (hab : a = b) (u : Ext2 R) (h1 : wI i + 2 = wK k + 2 + a)
              (h2 : wI i + 2 = wK k + 2 + b),
              ext2Act φ a (wK k + 2) u (extCast h1 (x i)) =
              ext2Act φ b (wK k + 2) u (extCast h2 (x i)) := by rintro a _ rfl _ _ _; rfl
          exact (hsub hdeg _ _ _).symm
        · simp only [hji, ↓reduceDIte, ↓reduceIte] at hf ⊢; simp [hf]
      · simp only [hkj, ↓reduceDIte, ↓reduceIte] at hg ⊢; simp [hg]
    · simp only [hki, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> first | omega | rfl

end Realization

end Lib.General.Algebra.Determinantal
