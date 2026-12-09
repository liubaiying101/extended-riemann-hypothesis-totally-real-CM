module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Finite Commutative Cocommutative Hopf Algebras and Primitive Dimension Bound

Defines `FiniteCommHopfAlg k S` (concretely inhabited by `FiniteCommHopfAlg.trivial k`), its
primitive subspace `primSubmodule H := {x : S | Δ x = x ⊗ 1 + 1 ⊗ x}`, and proves the elementary
characteristic-`p` Hopf dual bound `p ^ dim_k Prim(H) ≤ dim_k S` via the local height-1 quotient
of `Dual k S` and translation-invariant derivations.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- A commutative cocommutative Hopf algebra structure on a `k`-algebra `S`. -/
structure FiniteCommHopfAlg (k S : Type) [Field k] [CommRing S] [Algebra k S] where
  comul : S →ₐ[k] S ⊗[k] S
  counit : S →ₐ[k] k
  antipode : S →ₐ[k] S
  coassoc : (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map comul (AlgHom.id k S)).comp comul) =
      (Algebra.TensorProduct.map (AlgHom.id k S) comul).comp comul
  counit_left : (Algebra.TensorProduct.lid k S).toAlgHom.comp
      ((Algebra.TensorProduct.map counit (AlgHom.id k S)).comp comul) = AlgHom.id k S
  counit_right : (Algebra.TensorProduct.rid k k S).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k S) counit).comp comul) = AlgHom.id k S
  antipode_left : (Algebra.TensorProduct.lmul' k (S := S)).comp
      ((Algebra.TensorProduct.map antipode (AlgHom.id k S)).comp comul) =
      (Algebra.ofId k S).comp counit
  cocomm : (Algebra.TensorProduct.comm k S S).toAlgHom.comp comul = comul

/-- Concrete trivial Hopf algebra structure on the base field `k`. -/
def FiniteCommHopfAlg.trivial (k : Type) [Field k] : FiniteCommHopfAlg k k where
  comul := (Algebra.TensorProduct.lid k k).symm.toAlgHom
  counit := AlgHom.id k k
  antipode := AlgHom.id k k
  coassoc := by ext
  counit_left := by ext
  counit_right := by ext
  antipode_left := by ext
  cocomm := by ext

/-- Primitive elements `{x : S | Δ x = x ⊗ 1 + 1 ⊗ x}` as a `k`-submodule of `S`. -/
def primSubmodule {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) : Submodule k S where
  carrier := {x : S | H.comul x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change H.comul (x + y) = (x + y) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (x + y)
    rw [map_add, hx, hy, add_tmul, tmul_add]; abel
  smul_mem' c {x} hx := by
    change H.comul (c • x) = (c • x) ⊗ₜ[k] 1 + 1 ⊗ₜ[k] (c • x)
    rw [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

theorem counit_eq_zero_of_mem_primSubmodule {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) {x : S} (hx : x ∈ primSubmodule H) :
    H.counit x = 0 := by
  have h1 := congrArg (fun φ : S →ₐ[k] S => φ x) H.counit_left
  have hx' : H.comul x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := hx
  simp only [AlgHom.comp_apply, hx', map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_one] at h1
  simpa using congrArg H.counit (by simpa using sub_eq_zero.mpr h1 : H.counit x • (1 : S) = 0)

theorem antipode_eq_neg_of_mem_primSubmodule {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) {x : S} (hx : x ∈ primSubmodule H) :
    H.antipode x = -x := by
  have h1 := congrArg (fun φ : S →ₐ[k] S => φ x) H.antipode_left
  have hx' : H.comul x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := hx
  simp only [AlgHom.comp_apply, hx', counit_eq_zero_of_mem_primSubmodule H hx, map_zero, map_add,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at h1
  change H.antipode x * 1 + 1 * x = 0 at h1
  rw [mul_one, one_mul] at h1
  exact eq_neg_of_add_eq_zero_left h1

section DualBound

@[ext]
private structure DualAlg {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) where
  toFun : S →ₗ[k] k

section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] (H : FiniteCommHopfAlg k S)
private def dualEquiv : DualAlg H ≃ (S →ₗ[k] k) := ⟨DualAlg.toFun, DualAlg.mk, fun _ => rfl, fun _ => rfl⟩
private instance : AddCommGroup (DualAlg H) := (dualEquiv H).addCommGroup
private instance : Module k (DualAlg H) := ({ toEquiv := dualEquiv H, map_add' := fun _ _ => rfl } : DualAlg H ≃+ (S →ₗ[k] k)).module k
private def dualMul (f g : DualAlg H) : DualAlg H :=
  ⟨(TensorProduct.lid k k).toLinearMap.comp ((TensorProduct.map f.toFun g.toFun).comp H.comul.toLinearMap)⟩

private theorem dualMul_assoc (f g h : DualAlg H) : dualMul H (dualMul H f g) h = dualMul H f (dualMul H g h) := by
  ext s
  let fg := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map f.toFun g.toFun)
  let gh := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map g.toFun h.toFun)
  let ψL := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map fg h.toFun)
  let ψR := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map f.toFun gh)
  have hassoc : ψL = ψR.comp (Algebra.TensorProduct.assoc k k k S S S).toLinearMap := by
    apply TensorProduct.ext'; intro xy z
    induction xy using TensorProduct.inductionOn with
    | tmul x y => simp [ψL, ψR, fg, gh, smul_eq_mul, mul_assoc]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
  have hco := congrArg (fun φ : S →ₐ[k] S ⊗[k] (S ⊗[k] S) => ψR (φ s)) H.coassoc
  simp only [AlgHom.comp_apply] at hco
  change (TensorProduct.lid k k) ((TensorProduct.map (dualMul H f g).toFun h.toFun) (H.comul s)) =
    (TensorProduct.lid k k) ((TensorProduct.map f.toFun (dualMul H g h).toFun) (H.comul s))
  rw [show TensorProduct.map (dualMul H f g).toFun h.toFun = (TensorProduct.map fg h.toFun).comp (TensorProduct.map H.comul.toLinearMap LinearMap.id) by ext x y; rfl,
    show TensorProduct.map f.toFun (dualMul H g h).toFun = (TensorProduct.map f.toFun gh).comp (TensorProduct.map LinearMap.id H.comul.toLinearMap) by ext x y; rfl]
  change ψL ((Algebra.TensorProduct.map H.comul (AlgHom.id k S)) (H.comul s)) = ψR ((Algebra.TensorProduct.map (AlgHom.id k S) H.comul) (H.comul s))
  rw [hassoc]; exact hco

private theorem dualOne_mul (f : DualAlg H) : dualMul H ⟨H.counit.toLinearMap⟩ f = f := by
  ext s; have h2 := congrArg (fun φ : S →ₐ[k] S => f.toFun (φ s)) H.counit_left; simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2
  change ((TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map H.counit.toLinearMap f.toFun)) (H.comul s) = f.toFun s
  rw [show (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map H.counit.toLinearMap f.toFun) =
    (f.toFun.comp (Algebra.TensorProduct.lid k S).toLinearMap).comp (TensorProduct.map H.counit.toLinearMap LinearMap.id) by ext x y; simp [smul_eq_mul]]; exact h2

private theorem dualMul_comm (f g : DualAlg H) : dualMul H f g = dualMul H g f := by
  ext s; have h2 := congrArg (fun φ : S →ₐ[k] S ⊗[k] S => ((TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map g.toFun f.toFun)) (φ s)) H.cocomm
  simp only [AlgHom.comp_apply] at h2
  change ((TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map f.toFun g.toFun)) (H.comul s) = _
  rw [show (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map f.toFun g.toFun) =
    ((TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map g.toFun f.toFun)).comp (Algebra.TensorProduct.comm k S S).toLinearMap by ext x y; simp [smul_eq_mul, mul_comm]]; exact h2

private instance : CommRing (DualAlg H) where
  mul := dualMul H; mul_assoc := dualMul_assoc H; one := ⟨H.counit.toLinearMap⟩
  one_mul := dualOne_mul H; mul_one f := by change dualMul H f ⟨H.counit.toLinearMap⟩ = f; rw [dualMul_comm, dualOne_mul]
  zero_mul f := by ext s; change (TensorProduct.lid k k) ((TensorProduct.map (0 : S →ₗ[k] k) f.toFun) (H.comul s)) = 0; simp
  mul_zero f := by ext s; change (TensorProduct.lid k k) ((TensorProduct.map f.toFun (0 : S →ₗ[k] k)) (H.comul s)) = 0; simp
  left_distrib f g h := by ext s; change (TensorProduct.lid k k) ((TensorProduct.map f.toFun (g.toFun + h.toFun)) (H.comul s)) = _; simp [TensorProduct.map_add_right]; rfl
  right_distrib f g h := by ext s; change (TensorProduct.lid k k) ((TensorProduct.map (f.toFun + g.toFun) h.toFun) (H.comul s)) = _; simp [TensorProduct.map_add_left]; rfl
  mul_comm := dualMul_comm H

private instance : Algebra k (DualAlg H) :=
  Algebra.ofModule
    (fun c f g => by ext s; change (TensorProduct.lid k k) ((TensorProduct.map (c • f.toFun) g.toFun) (H.comul s)) = c * (TensorProduct.lid k k) ((TensorProduct.map f.toFun g.toFun) (H.comul s)); simp [TensorProduct.map_smul_left, smul_eq_mul])
    (fun c f g => by ext s; change (TensorProduct.lid k k) ((TensorProduct.map f.toFun (c • g.toFun)) (H.comul s)) = c * (TensorProduct.lid k k) ((TensorProduct.map f.toFun g.toFun) (H.comul s)); simp [TensorProduct.map_smul_right, smul_eq_mul])

private def eps : DualAlg H →ₐ[k] k where
  toFun f := f.toFun 1; map_one' := by change H.counit 1 = 1; simp
  map_mul' f g := by change (TensorProduct.lid k k) ((TensorProduct.map f.toFun g.toFun) (H.comul 1)) = f.toFun 1 * g.toFun 1; rw [map_one, Algebra.TensorProduct.one_def]; simp [smul_eq_mul]
  map_zero' := rfl; map_add' _ _ := rfl
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one]; change c • H.counit 1 = c; simp [smul_eq_mul]

private def dualDeriv (v : S) : DualAlg H →ₗ[k] DualAlg H where
  toFun f := ⟨f.toFun.comp (LinearMap.mulRight k v)⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem dualDeriv_mul {v : S} (hv : v ∈ primSubmodule H) (f g : DualAlg H) :
    dualDeriv H v (f * g) = dualDeriv H v f * g + f * dualDeriv H v g := by
  ext s; have hv' : H.comul v = v ⊗ₜ[k] 1 + 1 ⊗ₜ[k] v := hv
  change (TensorProduct.lid k k) ((TensorProduct.map f.toFun g.toFun) (H.comul (s * v))) =
    (TensorProduct.lid k k) ((TensorProduct.map (dualDeriv H v f).toFun g.toFun) (H.comul s)) +
    (TensorProduct.lid k k) ((TensorProduct.map f.toFun (dualDeriv H v g).toFun) (H.comul s))
  rw [map_mul, hv']
  induction H.comul s using TensorProduct.inductionOn with
  | tmul a b => simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul]; rfl
  | add x y hx hy => simp only [add_mul, map_add] at hx hy ⊢; rw [hx, hy]; ring

end

private def splits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: as => (splits as).map (fun p => (a :: p.1, p.2)) ++ (splits as).map (fun p => (p.1, a :: p.2))

private theorem splits_length {α : Type*} : ∀ (L : List α) p, p ∈ splits L → p.1.length + p.2.length = L.length
  | [], _, hp => by simp [splits] at hp; rw [hp]; rfl
  | a :: as, p, hp => by
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> · have := splits_length as q hq; simp; omega

private theorem splits_multiset {α : Type*} : ∀ (L : List α) p, p ∈ splits L → Multiset.ofList p.1 + Multiset.ofList p.2 = Multiset.ofList L
  | [], _, hp => by simp [splits] at hp; rw [hp]; rfl
  | a :: as, p, hp => by
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · change (a ::ₘ Multiset.ofList q.1) + Multiset.ofList q.2 = a ::ₘ Multiset.ofList as; rw [Multiset.cons_add, splits_multiset as q hq]
    · change Multiset.ofList q.1 + (a ::ₘ Multiset.ofList q.2) = a ::ₘ Multiset.ofList as; rw [Multiset.add_cons, splits_multiset as q hq]

private theorem splits_count_nil {α : Type*} [DecidableEq α] : ∀ L : List α, ((splits L).filter (fun p => decide (p.1 = []))).length = 1
  | [] => rfl
  | a :: as => by
    simp only [splits, List.filter_append, List.length_append, List.filter_map, List.length_map]
    change (List.filter (fun x => decide (a :: x.1 = [])) (splits as)).length + (List.filter (fun x => decide (x.1 = [])) (splits as)).length = 1
    rw [show (List.filter (fun x => decide (a :: x.1 = [])) (splits as)).length = 0 by simp, splits_count_nil as]

private theorem splits_count_singleton {α : Type*} [DecidableEq α] (j : α) :
    ∀ L : List α, ((splits L).filter (fun p => decide (p.1 = [j]))).length = L.count j
  | [] => rfl
  | a :: as => by
    simp only [splits, List.filter_append, List.length_append, List.filter_map, List.length_map]
    have h1 : (List.filter (fun x => decide (a :: x.1 = [j])) (splits as)).length = if a = j then 1 else 0 := by
      by_cases ha : a = j
      · subst ha; simpa using splits_count_nil as
      · simp [ha]
    change (List.filter (fun x => decide (a :: x.1 = [j])) (splits as)).length + (List.filter (fun x => decide (x.1 = [j])) (splits as)).length = (a :: as).count j
    rw [h1, splits_count_singleton j as, List.count_cons]; by_cases ha : a = j <;> simp [ha, add_comm]

section
variable {A k : Type*} [CommRing A] [Field k] [Algebra k A] {r : ℕ}

private def applyDeriv (D : Fin r → (A →ₗ[k] A)) : List (Fin r) → A →ₗ[k] A
  | [] => LinearMap.id
  | i :: L => (D i).comp (applyDeriv D L)

private theorem applyDeriv_mul (D : Fin r → (A →ₗ[k] A)) (hD : ∀ i x y, D i (x * y) = D i x * y + x * D i y) :
    ∀ (L : List (Fin r)) (x y : A), applyDeriv D L (x * y) = ((splits L).map (fun p => applyDeriv D p.1 x * applyDeriv D p.2 y)).sum
  | [], x, y => by simp [applyDeriv, splits]
  | i :: L, x, y => by
    simp only [applyDeriv, LinearMap.comp_apply]; rw [applyDeriv_mul D hD L x y, map_list_sum, List.map_map]
    simp only [splits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rw [show ((splits L).map (fun p => D i (applyDeriv D p.1 x * applyDeriv D p.2 y))).sum =
      ((splits L).map (fun p => D i (applyDeriv D p.1 x) * applyDeriv D p.2 y + applyDeriv D p.1 x * D i (applyDeriv D p.2 y))).sum by
      congr 1; exact List.map_congr_left (fun p _ => hD i _ _), List.sum_map_add]; rfl

private theorem list_sum_map_eq_filter_const {β : Type*} (xs : List β) (P : β → Bool) (f : β → k) (c : k)
    (h0 : ∀ x ∈ xs, P x = false → f x = 0) (hc : ∀ x ∈ xs, P x = true → f x = c) :
    (xs.map f).sum = ((xs.filter P).length : k) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : P x
    · simp [h0 x List.mem_cons_self hp, ih (fun y hy => h0 y (List.mem_cons_of_mem x hy)) (fun y hy => hc y (List.mem_cons_of_mem x hy))]
    · simp [hc x List.mem_cons_self hp, ih (fun y hy => h0 y (List.mem_cons_of_mem x hy)) (fun y hy => hc y (List.mem_cons_of_mem x hy)), add_mul, add_comm]

private theorem eps_applyDeriv_lt (ε : A →ₐ[k] k) (D : Fin r → (A →ₗ[k] A)) (hD : ∀ i x y, D i (x * y) = D i x * y + x * D i y) :
    ∀ (M : List A) (L : List (Fin r)), (∀ u ∈ M, ε u = 0) → L.length < M.length → ε (applyDeriv D L M.prod) = 0
  | [], L, _, hlen => by simp at hlen
  | u :: M, L, hM, hlen => by
    rw [List.prod_cons, applyDeriv_mul D hD L u M.prod, map_list_sum, List.map_map]
    apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz
    rcases hz with ⟨⟨l, s⟩, hp, rfl⟩; simp only [Function.comp_def, map_mul]
    by_cases hl : l = []
    · subst hl; simp [applyDeriv, hM u List.mem_cons_self]
    · have hlpos : 0 < l.length := List.length_pos_of_ne_nil hl
      have hslen := splits_length L (l, s) hp
      rw [eps_applyDeriv_lt ε D hD M s (fun v hv => hM v (List.mem_cons_of_mem u hv)) (by simp at hlen hslen; omega), mul_zero]

private theorem eps_applyDeriv_eq (ε : A →ₐ[k] k) (D : Fin r → (A →ₗ[k] A))
    (hD : ∀ i x y, D i (x * y) = D i x * y + x * D i y) (t : Fin r → A) (ht0 : ∀ j, ε (t j) = 0)
    (htD : ∀ i j, ε (D i (t j)) = if i = j then 1 else 0) :
    ∀ (M L : List (Fin r)), L.length = M.length →
      ε (applyDeriv D L (M.map t).prod) = if Multiset.ofList L = Multiset.ofList M then ∏ i : Fin r, ((L.count i).factorial : k) else 0
  | [], L, hlen => by have hL : L = [] := List.eq_nil_of_length_eq_zero hlen; subst hL; simp [applyDeriv]
  | j :: M, L, hlen => by
    rw [List.map_cons, List.prod_cons, applyDeriv_mul D hD L (t j) (M.map t).prod, map_list_sum, List.map_map]
    have hM0 : ∀ u ∈ M.map t, ε u = 0 := fun u hu => by rcases List.mem_map.mp hu with ⟨a, _, rfl⟩; exact ht0 a
    let c : k := if Multiset.ofList L = Multiset.ofList (j :: M) then ∏ i : Fin r, ((M.count i).factorial : k) else 0
    have hsum := list_sum_map_eq_filter_const (splits L) (fun p => decide (p.1 = [j]))
      (fun p => ε (applyDeriv D p.1 (t j) * applyDeriv D p.2 (M.map t).prod)) c
      (fun p hp hne => by
        rcases p with ⟨l, s⟩; simp only [decide_eq_false_iff_not] at hne; rw [map_mul]
        by_cases hl0 : l.length = 0
        · have : l = [] := List.eq_nil_of_length_eq_zero hl0; subst this; simp [applyDeriv, ht0 j]
        · by_cases hl1 : l.length = 1
          · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hl1; subst hi; simp [applyDeriv, htD i j, show i ≠ j from fun h => hne (by rw [h])]
          · have hslen := splits_length L (l, s) hp
            rw [eps_applyDeriv_lt ε D hD (M.map t) s hM0 (by simp at hlen hslen ⊢; omega), mul_zero])
      (fun p hp heq => by
        rcases p with ⟨l, s⟩; simp only [decide_eq_true_eq] at heq; subst heq
        have hslen := splits_length L ([j], s) hp
        have hsM : s.length = M.length := by simp at hlen hslen ⊢; omega
        have hms : j ::ₘ Multiset.ofList s = Multiset.ofList L := by simpa using splits_multiset L ([j], s) hp
        rw [map_mul, show ε (applyDeriv D [j] (t j)) = 1 by simp [applyDeriv, htD j j], one_mul, eps_applyDeriv_eq ε D hD t ht0 htD M s hsM]
        by_cases hLM : Multiset.ofList L = Multiset.ofList (j :: M)
        · have hsM_ms : Multiset.ofList s = Multiset.ofList M := by simpa using hms.trans hLM
          simp only [c, hLM, ↓reduceIte, hsM_ms]
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 2; simpa using congrArg (Multiset.count i) hsM_ms
        · have hsM_ms : Multiset.ofList s ≠ Multiset.ofList M := fun h => hLM (by rw [← hms, h]; rfl)
          simp only [c, hLM, hsM_ms, ↓reduceIte])
    change (List.map (fun p => ε (applyDeriv D p.1 (t j) * applyDeriv D p.2 (M.map t).prod)) (splits L)).sum = _
    rw [hsum, splits_count_singleton j L]
    by_cases hLM : Multiset.ofList L = Multiset.ofList (j :: M)
    · simp only [c, hLM, ↓reduceIte]
      have hcnt : ∀ i, L.count i = (j :: M).count i := fun i => by simpa using congrArg (Multiset.count i) hLM
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((M.count i).factorial : k)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i => ((L.count i).factorial : k)) (Finset.mem_univ j),
        hcnt j, List.count_cons_self, Nat.factorial_succ, Nat.cast_mul,
        show ∏ i ∈ Finset.univ.erase j, ((M.count i).factorial : k) = ∏ i ∈ Finset.univ.erase j, ((L.count i).factorial : k) from
          Finset.prod_congr rfl fun i hi => by rw [hcnt i, List.count_cons_of_ne (Finset.ne_of_mem_erase hi).symm], mul_assoc]
    · simp only [c, hLM, ↓reduceIte, mul_zero]

end

private def listOfFn {r : ℕ} (a : Fin r → ℕ) : List (Fin r) := (List.finRange r).flatMap (fun i => List.replicate (a i) i)

private theorem listOfFn_count_aux {r : ℕ} (a : Fin r → ℕ) :
    ∀ (l : List (Fin r)), l.Nodup → ∀ i ∈ l, (l.flatMap (fun j => List.replicate (a j) j)).count i = a i
  | [], _, _, hi => by simp at hi
  | x :: xs, hnd, i, hi => by
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.count_append]
    by_cases hix : i = x
    · subst hix; have h0 : (xs.flatMap (fun j => List.replicate (a j) j)).count i = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]; rintro ⟨y, hy, hyi⟩; exact hnd.1 ((List.eq_of_mem_replicate hyi) ▸ hy)
      simp [h0]
    · have h1 : (List.replicate (a x) x).count i = 0 := by rw [List.count_eq_zero]; intro h; exact hix (List.eq_of_mem_replicate h)
      rw [h1, zero_add]; exact listOfFn_count_aux a xs hnd.2 i (by simpa [hix] using hi)

private theorem listOfFn_count {r : ℕ} (a : Fin r → ℕ) (i : Fin r) : (listOfFn a).count i = a i :=
  listOfFn_count_aux a (List.finRange r) (List.nodup_finRange r) i (List.mem_finRange i)

private theorem listOfFn_prod_aux {A : Type*} [CommRing A] {r : ℕ} (a : Fin r → ℕ) (t : Fin r → A) :
    ∀ l : List (Fin r), ((l.flatMap (fun j => List.replicate (a j) j)).map t).prod = (l.map (fun j => t j ^ a j)).prod
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, listOfFn_prod_aux a t xs]

end DualBound

/-- For a finite-dimensional commutative cocommutative Hopf algebra `H` over a field `k` of prime
characteristic `p`, the primitive subspace satisfies `p ^ dim_k Prim(H) ≤ dim_k S`. -/
theorem pow_finrank_primSubmodule_le {k S : Type} [Field k] [CommRing S] [Algebra k S]
    [FiniteDimensional k S] (H : FiniteCommHopfAlg k S)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    p ^ Module.finrank k (primSubmodule H) ≤ Module.finrank k S := by
  classical
  let r := Module.finrank k (primSubmodule H); let b := Module.finBasis k (primSubmodule H)
  let ι : (Fin r → k) →ₗ[k] S := Fintype.linearCombination k (fun i : Fin r => (b i : S))
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]; intro c hc; ext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c (Submodule.coe_eq_zero.mp (by simpa [ι, Fintype.linearCombination_apply] using hc)) i
  choose f' hf' using fun j : Fin r => LinearMap.dualMap_surjective_of_injective hι (LinearMap.proj j)
  let t : Fin r → DualAlg H := fun j => ⟨f' j⟩ - algebraMap k (DualAlg H) (eps H ⟨f' j⟩)
  have ht0 : ∀ j, eps H (t j) = 0 := fun j => by simp [t]
  let D : Fin r → (DualAlg H →ₗ[k] DualAlg H) := fun i => dualDeriv H (b i : S)
  have hD : ∀ i x y, D i (x * y) = D i x * y + x * D i y := fun i => dualDeriv_mul H (b i).2
  have htD : ∀ i j, eps H (D i (t j)) = if i = j then 1 else 0 := fun i j => by
    have h1 : (D i (t j)).toFun 1 = (t j).toFun (b i : S) := by change (t j).toFun (1 * (b i : S)) = _; rw [one_mul]
    change (D i (t j)).toFun 1 = _; rw [h1]
    have hsub : (t j).toFun (b i : S) = f' j (b i : S) - eps H ⟨f' j⟩ * H.counit (b i : S) := by
      change (f' j - (eps H ⟨f' j⟩ • H.counit.toLinearMap)) (b i : S) = _; simp [smul_eq_mul]
    rw [hsub, counit_eq_zero_of_mem_primSubmodule H (b i).2, mul_zero, sub_zero]
    simpa [ι, LinearMap.dualMap_apply, Fintype.linearCombination_apply_single, Pi.single_apply, eq_comm] using
      congrArg (fun φ : Module.Dual k (Fin r → k) => φ (Pi.single i 1)) (hf' j)
  have hli : LinearIndependent k (fun a : Fin r → Fin p => ∏ i : Fin r, t i ^ (a i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
    let S0 : Finset (Fin r → Fin p) := Finset.univ.filter (fun a => c a ≠ 0)
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := Finset.exists_min_image S0
      (fun a => (listOfFn (fun i => (a i : ℕ))).length) (let ⟨a, ha⟩ := hne; ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
    have hca₀ : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
    let L₀ := listOfFn (fun i => (a₀ i : ℕ))
    have h0 := congrArg (fun x => eps H (applyDeriv D L₀ x)) hc; rw [map_sum, map_sum, map_zero, map_zero] at h0
    have hprod : ∀ a : Fin r → Fin p, ((listOfFn (fun i => (a i : ℕ))).map t).prod = ∏ i : Fin r, t i ^ (a i : ℕ) :=
      fun a => by dsimp [listOfFn]; rw [listOfFn_prod_aux, ← Fin.prod_univ_def (fun i => t i ^ (a i : ℕ))]
    have ha₀_val : eps H (applyDeriv D L₀ (c a₀ • ∏ i : Fin r, t i ^ (a₀ i : ℕ))) =
        c a₀ * ∏ i : Fin r, (((a₀ i : ℕ).factorial : ℕ) : k) := by
      rw [LinearMap.map_smul, map_smul, smul_eq_mul, ← hprod a₀, eps_applyDeriv_eq (eps H) D hD t ht0 htD L₀ L₀ rfl]
      simp [L₀, listOfFn_count]
    have hsum_eq : ∑ a : Fin r → Fin p, eps H (applyDeriv D L₀ (c a • ∏ i : Fin r, t i ^ (a i : ℕ))) =
        eps H (applyDeriv D L₀ (c a₀ • ∏ i : Fin r, t i ^ (a₀ i : ℕ))) := by
      refine Finset.sum_eq_single a₀ (fun a _ ha => ?_) (fun h => absurd (Finset.mem_univ a₀) h)
      rw [LinearMap.map_smul, map_smul, smul_eq_mul]
      by_cases hca : c a = 0
      · simp [hca]
      · have hlen_le := ha₀_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩)
        let Ma := listOfFn (fun i => (a i : ℕ)); rw [← hprod a]
        by_cases hlen_lt : L₀.length < Ma.length
        · have hM0 : ∀ u ∈ Ma.map t, eps H u = 0 := fun u hu => by rcases List.mem_map.mp hu with ⟨i, _, rfl⟩; exact ht0 i
          rw [eps_applyDeriv_lt (eps H) D hD (Ma.map t) L₀ hM0 (by simpa [List.length_map] using hlen_lt), mul_zero]
        · have hms_ne : Multiset.ofList L₀ ≠ Multiset.ofList Ma := fun hms => ha (funext fun i => Fin.ext (by
            have hc1 := congrArg (Multiset.count i) hms; simpa only [Multiset.coe_count, L₀, Ma, listOfFn_count] using hc1.symm))
          rw [eps_applyDeriv_eq (eps H) D hD t ht0 htD Ma L₀ (le_antisymm hlen_le (not_lt.mp hlen_lt))]; simp [hms_ne]
    rw [hsum_eq, ha₀_val] at h0
    have hfac : ∏ i : Fin r, (((a₀ i : ℕ).factorial : ℕ) : k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _; rw [Ne, CharP.cast_eq_zero_iff k p]
      exact mt (Nat.Prime.dvd_factorial Fact.out).mp (not_le_of_gt (a₀ i).isLt)
    exact hca₀ ((mul_eq_zero.mp h0).resolve_right hfac)
  let e : DualAlg H ≃ₗ[k] Module.Dual k S :=
    ({ toEquiv := dualEquiv H, map_add' := fun _ _ => rfl } : DualAlg H ≃+ Module.Dual k S).linearEquiv k
  have : Module.Finite k (DualAlg H) := Module.Finite.equiv e.symm
  have hle := hli.fintype_card_le_finrank; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  rwa [LinearEquiv.finrank_eq e, Subspace.dual_finrank_eq] at hle

end Lib.HilbertModularForms.Geometry.Engine
