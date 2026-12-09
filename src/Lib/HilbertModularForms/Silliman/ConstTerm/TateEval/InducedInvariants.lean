module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Tactic.TypeStar

/-!
# Invariants of Induced Fiber Families

Let `H` act on a type `Z`, let `M : Z → Type*` be a family of additive groups and
let `ρ h : (∀ z, M z) →+ (∀ z, M z)` be an action which is *local*: `(ρ h f) (h • z)` only depends
on `f z`. Given orbit representatives `rep : ι → Z`, `inducedInvariantsEquiv` identifies the
`H`-invariants of `∀ z, M z` with `∀ i, stabInv ρ (rep i)`, where `stabInv ρ z` consists of the
`m : M z` fixed by every stabilizer element. No division by stabilizer orders is used.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section InducedInvariants

variable {H : Type*} [Group H] {Z : Type*} [MulAction H Z] {M : Z → Type*}
  [∀ z, AddCommGroup (M z)]

/-- Stabilizer invariants of `M z` for a (local) action `ρ` on `∀ z, M z`. -/
def stabInv (ρ : H → (∀ z, M z) →+ (∀ z, M z)) (z : Z) : AddSubgroup (M z) where
  carrier := {m | ∀ h : H, h • z = z → ρ h (Pi.single z m) z = m}
  zero_mem' h _ := by simp
  add_mem' {a b} ha hb h hh := by
    change ρ h (Pi.single z (a + b)) z = a + b
    rw [Pi.single_add, map_add, Pi.add_apply, ha h hh, hb h hh]
  neg_mem' {a} ha h hh := by
    change ρ h (Pi.single z (-a)) z = -a
    rw [Pi.single_neg, map_neg, Pi.neg_apply, ha h hh]

/-- `H`-invariants of `∀ z, M z` for an action `ρ`. -/
def invSub (ρ : H → (∀ z, M z) →+ (∀ z, M z)) : AddSubgroup (∀ z, M z) where
  carrier := {f | ∀ h : H, ρ h f = f}
  zero_mem' h := map_zero _
  add_mem' {a b} ha hb h := by rw [map_add, ha h, hb h]
  neg_mem' {a} ha h := by rw [map_neg, ha h]

variable (ρ : H → (∀ z, M z) →+ (∀ z, M z))
  (hρ_one : ∀ f, ρ 1 f = f) (hρ_mul : ∀ g h f, ρ (g * h) f = ρ g (ρ h f))
  (hloc : ∀ (h : H) (f f' : ∀ z, M z) (z w : Z), h • z = w → f z = f' z → ρ h f w = ρ h f' w)

include hloc in
theorem mem_stabInv_iff {z : Z} (m : M z) :
    m ∈ stabInv ρ z ↔ ∀ (h : H) (f : ∀ z, M z), h • z = z → f z = m → ρ h f z = m := by
  refine ⟨fun hm h f hh hf ↦ ?_, fun hm h hh ↦ hm h _ hh (Pi.single_eq_same z m)⟩
  rw [hloc h f (Pi.single z m) z z hh (by rw [hf, Pi.single_eq_same])]
  exact hm h hh

include hρ_mul hloc in
private theorem stab_eval_indep {z w : Z} {m : M z} (hm : m ∈ stabInv ρ z) (h₁ h₂ : H)
    (hw₁ : h₁ • z = w) (hw₂ : h₂ • z = w) :
    ρ h₁ (Pi.single z m) w = ρ h₂ (Pi.single z m) w := by
  have hs : (h₂⁻¹ * h₁) • z = z := by rw [mul_smul, hw₁, ← hw₂, inv_smul_smul]
  have hh₁ : h₁ = h₂ * (h₂⁻¹ * h₁) := by group
  rw [hh₁, hρ_mul]
  refine hloc h₂ _ _ z w hw₂ ?_
  rw [Pi.single_eq_same]
  exact hm _ hs

variable {ι : Type*} (rep : ι → Z) (horb : ∀ z, ∃ i, ∃ h : H, h • rep i = z)
  (huniq : ∀ i j (h : H), h • rep i = rep j → i = j)

/-- Chosen orbit index of `z`. -/
def orbIdx (z : Z) : ι := (horb z).choose

/-- Chosen group element moving `rep (orbIdx z)` to `z`. -/
def orbElt (z : Z) : H := (horb z).choose_spec.choose

theorem orbElt_smul (z : Z) : orbElt rep horb z • rep (orbIdx rep horb z) = z :=
  (horb z).choose_spec.choose_spec

/-- Induced family extending stabilizer-invariant values at representatives. -/
def inducedFamily (m : ∀ i, stabInv ρ (rep i)) : ∀ z, M z := fun z ↦
  ρ (orbElt rep horb z) (Pi.single (rep (orbIdx rep horb z)) (m (orbIdx rep horb z)).1) z

include hρ_mul hloc in
private theorem inducedFamily_eval_aux (m : ∀ i, stabInv ρ (rep i)) :
    ∀ (i j : ι), i = j → ∀ (h₁ h₂ : H) (w : Z), h₁ • rep i = w → h₂ • rep j = w →
      ρ h₁ (Pi.single (rep i) (m i).1) w = ρ h₂ (Pi.single (rep j) (m j).1) w := by
  rintro i _ rfl h₁ h₂ w hw₁ hw₂
  exact stab_eval_indep ρ hρ_mul hloc (m i).2 h₁ h₂ hw₁ hw₂

include hρ_mul hloc huniq in
theorem inducedFamily_mem_invSub (m : ∀ i, stabInv ρ (rep i)) :
    inducedFamily ρ rep horb m ∈ invSub ρ := by
  intro g
  funext w
  let z := g⁻¹ • w
  have hgz : g • z = w := smul_inv_smul g w
  have h1 : ρ g (inducedFamily ρ rep horb m) w =
      ρ g (ρ (orbElt rep horb z) (Pi.single (rep (orbIdx rep horb z))
        (m (orbIdx rep horb z)).1)) w :=
    hloc g _ _ z w hgz rfl
  rw [h1, ← hρ_mul]
  have hz := orbElt_smul rep horb z
  have hw := orbElt_smul rep horb w
  have hij : orbIdx rep horb z = orbIdx rep horb w := by
    refine huniq _ _ ((orbElt rep horb w)⁻¹ * (g * orbElt rep horb z)) ?_
    rw [mul_smul, mul_smul, hz, hgz]
    exact inv_smul_eq_iff.mpr hw.symm
  exact inducedFamily_eval_aux ρ hρ_mul hloc rep m _ _ hij _ _ w
    (by rw [mul_smul, hz, hgz]) hw

include hρ_one hρ_mul hloc huniq in
theorem inducedFamily_rep (m : ∀ i, stabInv ρ (rep i)) (j : ι) :
    inducedFamily ρ rep horb m (rep j) = (m j).1 := by
  have hj := orbElt_smul rep horb (rep j)
  have hij : orbIdx rep horb (rep j) = j := huniq _ _ _ hj
  have h := inducedFamily_eval_aux ρ hρ_mul hloc rep m _ _ hij (orbElt rep horb (rep j)) 1
    (rep j) hj (one_smul H (rep j))
  change ρ _ _ (rep j) = _
  rw [h, hρ_one, Pi.single_eq_same]

/-- **Induced invariants:** `H`-invariants of `∀ z, M z` are additively equivalent to the product
of stabilizer invariants at orbit representatives. -/
def inducedInvariantsEquiv : invSub ρ ≃+ ∀ i, stabInv ρ (rep i) where
  toFun f i := ⟨f.1 (rep i), fun h hh ↦ by
    rw [hloc h _ f.1 (rep i) (rep i) hh (Pi.single_eq_same _ _)]
    exact congrFun (f.2 h) (rep i)⟩
  invFun m := ⟨inducedFamily ρ rep horb m,
    inducedFamily_mem_invSub ρ hρ_mul hloc rep horb huniq m⟩
  left_inv f := by
    refine Subtype.ext (funext fun z ↦ ?_)
    change ρ (orbElt rep horb z) (Pi.single (rep (orbIdx rep horb z))
      (f.1 (rep (orbIdx rep horb z)))) z = f.1 z
    rw [hloc _ _ f.1 _ z (orbElt_smul rep horb z) (Pi.single_eq_same _ _)]
    exact congrFun (f.2 _) z
  right_inv m := funext fun j ↦ Subtype.ext (inducedFamily_rep ρ hρ_one hρ_mul hloc rep horb huniq m j)
  map_add' _ _ := rfl

theorem inducedInvariantsEquiv_apply (f : invSub ρ) (i : ι) :
    (inducedInvariantsEquiv ρ hρ_one hρ_mul hloc rep horb huniq f i).1 = f.1 (rep i) :=
  rfl

end InducedInvariants

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
