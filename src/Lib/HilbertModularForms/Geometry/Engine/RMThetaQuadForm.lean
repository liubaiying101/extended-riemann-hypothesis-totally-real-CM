module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Finite Quadratic Modules, Orthogonal Complements, and Isotropic Quotient Reduction

Defines `FiniteQuadForm Q` for an even unit-modulus quadratic map `q : Q → ℂ` on an abelian
group `Q` whose associated symmetric pairing `b x y := q (x + y) / (q x * q y)` is bilinear
and nondegenerate. Proves `sum_mul_star_sum`, `card_mul_card_perp`, `perp_perp`,
`splitting_of_nondeg`, and `isotropic_quotient_reduction` for the Milgram–Braun Gauss sum proof.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Sum of a multiplicative `ℂ`-valued character on a finite abelian group. -/
lemma addChar_sum_eq {H : Type*} [AddCommGroup H] [Fintype H] (χ : H → ℂ)
    (_h0 : χ 0 = 1) (hadd : ∀ x y, χ (x + y) = χ x * χ y) :
    ∑ x : H, χ x = if ∀ x, χ x = 1 then (Fintype.card H : ℂ) else 0 := by
  split_ifs with htriv
  · simp [htriv]
  · push Not at htriv; obtain ⟨x₀, hx₀⟩ := htriv
    have hshift : χ x₀ * ∑ x : H, χ x = ∑ x : H, χ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_equiv (Equiv.addLeft x₀) (fun _ ↦ by simp) fun x _ ↦ (hadd x₀ x).symm
    have hmul : (χ x₀ - 1) * ∑ x : H, χ x = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx₀)

/-- Complex conjugate equals inverse for unit-norm complex numbers. -/
lemma unit_complex_star_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have h1 : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj]; norm_cast; rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hmul : star z * z = 1 := mul_comm z (star z) ▸ h1
  exact eq_inv_of_mul_eq_one_left hmul

/-- Even unit-modulus quadratic function on an abelian group with nondegenerate bicharacter. -/
structure FiniteQuadForm (Q : Type*) [AddCommGroup Q] where
  q : Q → ℂ
  q_zero : q 0 = 1
  q_neg : ∀ x, q (-x) = q x
  q_norm : ∀ x, ‖q x‖ = 1
  b_add_left : ∀ x₁ x₂ y, q (x₁ + x₂ + y) / (q (x₁ + x₂) * q y) =
    (q (x₁ + y) / (q x₁ * q y)) * (q (x₂ + y) / (q x₂ * q y))
  b_nondeg : ∀ x, (∀ y, q (x + y) / (q x * q y) = 1) → x = 0

namespace FiniteQuadForm

variable {Q : Type*} [AddCommGroup Q] (F : FiniteQuadForm Q)

/-- Associated symmetric bicharacter `b x y = q (x + y) / (q x * q y)`. -/
def b (x y : Q) : ℂ := F.q (x + y) / (F.q x * F.q y)

lemma q_ne_zero (x : Q) : F.q x ≠ 0 := fun h ↦ by have := F.q_norm x; simp [h] at this

lemma b_symm (x y : Q) : F.b x y = F.b y x := by simp only [b, add_comm x y, mul_comm (F.q x)]

lemma b_add_left' (x₁ x₂ y : Q) : F.b (x₁ + x₂) y = F.b x₁ y * F.b x₂ y := F.b_add_left x₁ x₂ y

lemma b_add_right (x y₁ y₂ : Q) : F.b x (y₁ + y₂) = F.b x y₁ * F.b x y₂ := by
  rw [F.b_symm x (y₁ + y₂), F.b_add_left', F.b_symm y₁ x, F.b_symm y₂ x]

lemma b_zero_left (y : Q) : F.b 0 y = 1 := by simp [b, F.q_zero, F.q_ne_zero y]

lemma b_zero_right (x : Q) : F.b x 0 = 1 := by rw [F.b_symm, F.b_zero_left]

lemma b_neg_left (x y : Q) : F.b (-x) y = (F.b x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← F.b_add_left', neg_add_cancel, F.b_zero_left]

lemma b_neg_right (x y : Q) : F.b x (-y) = (F.b x y)⁻¹ := by
  rw [F.b_symm, F.b_neg_left, F.b_symm]

lemma b_ne_zero (x y : Q) : F.b x y ≠ 0 :=
  div_ne_zero (F.q_ne_zero _) (mul_ne_zero (F.q_ne_zero _) (F.q_ne_zero _))

lemma b_norm (x y : Q) : ‖F.b x y‖ = 1 := by simp [b, F.q_norm]

lemma q_add (x y : Q) : F.q (x + y) = F.q x * F.q y * F.b x y := by
  rw [b, mul_comm (F.q x * F.q y), div_mul_cancel₀ _ (mul_ne_zero (F.q_ne_zero x) (F.q_ne_zero y))]

lemma sq_q_eq_b (x : Q) : F.q x ^ 2 = F.b x x := by
  have h := F.q_add x (-x)
  rw [add_neg_cancel, F.q_zero, F.q_neg, F.b_neg_right, ← sq] at h
  have h' : F.b x x = (F.q x ^ 2 * (F.b x x)⁻¹) * F.b x x := by simpa using congrArg (· * F.b x x) h
  rwa [mul_assoc, inv_mul_cancel₀ (F.b_ne_zero x x), mul_one, eq_comm] at h'

lemma q_nsmul (x : Q) (m : ℕ) : F.q (m • x) = F.q x ^ (m ^ 2) := by
  suffices h : ∀ k : ℕ, F.q (k • x) = F.q x ^ (k ^ 2) ∧ F.q ((k + 1) • x) = F.q x ^ ((k + 1) ^ 2) from
    (h m).1
  intro k; induction k with
  | zero => simp [F.q_zero]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : (k + 2) • x = (k + 1) • x + x := succ_nsmul x (k + 1)
    have h2 : k • x = (k + 1) • x + (-x) := by rw [succ_nsmul, add_neg_cancel_right]
    have hmul : F.q ((k + 2) • x) * F.q (k • x) = F.q ((k + 1) • x) ^ 2 * F.q x ^ 2 := by
      rw [h1, h2, F.q_add ((k + 1) • x) x, F.q_add ((k + 1) • x) (-x), F.q_neg, F.b_neg_right]
      have hb := mul_inv_cancel₀ (F.b_ne_zero ((k + 1) • x) x)
      calc _ = F.q ((k + 1) • x) ^ 2 * F.q x ^ 2 * (F.b _ _ * (F.b _ _)⁻¹) := by ring
        _ = _ := by rw [hb, mul_one]
    rw [ih.1, ih.2] at hmul
    apply mul_right_cancel₀ (pow_ne_zero (k ^ 2) (F.q_ne_zero x))
    rw [hmul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

lemma b_nsmul_left (m : ℕ) (x y : Q) : F.b (m • x) y = F.b x y ^ m := by
  induction m with
  | zero => simp [F.b_zero_left]
  | succ m ih => rw [add_smul, one_smul, F.b_add_left', ih, pow_succ]

lemma b_nsmul_right (x : Q) (m : ℕ) (y : Q) : F.b x (m • y) = F.b x y ^ m := by
  rw [F.b_symm, F.b_nsmul_left, F.b_symm]

/-- Orthogonal complement subgroup with respect to `F.b`. -/
def perp (H : AddSubgroup Q) : AddSubgroup Q where
  carrier := {x | ∀ h ∈ H, F.b x h = 1}
  zero_mem' h _ := F.b_zero_left h
  add_mem' hx₁ hx₂ h hh := by rw [F.b_add_left', hx₁ h hh, hx₂ h hh, one_mul]
  neg_mem' hx h hh := by rw [F.b_neg_left, hx h hh, inv_one]

section FiniteCard

variable [Fintype Q]

lemma sum_mul_star_sum :
    (∑ x : Q, F.q x) * star (∑ x : Q, F.q x) = (Fintype.card Q : ℂ) := by
  rw [star_sum, Finset.sum_mul]
  calc ∑ x : Q, F.q x * ∑ y : Q, star (F.q y)
      = ∑ y : Q, ∑ x : Q, F.q x * (F.q y)⁻¹ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [unit_complex_star_eq_inv (F.q_norm x), mul_comm]
    _ = ∑ y : Q, ∑ h : Q, F.q (y + h) * (F.q y)⁻¹ :=
        Finset.sum_congr rfl fun y _ ↦
          (Finset.sum_equiv (Equiv.addLeft y) (fun _ ↦ by simp) fun _ _ ↦ rfl).symm
    _ = ∑ h : Q, F.q h * ∑ y : Q, F.b y h := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [F.q_add y h]
        calc F.q y * F.q h * F.b y h * (F.q y)⁻¹
            = F.q h * F.b y h * (F.q y * (F.q y)⁻¹) := by ring
          _ = F.q h * F.b y h := by rw [mul_inv_cancel₀ (F.q_ne_zero y), mul_one]
    _ = ∑ h : Q, F.q h * if h = 0 then (Fintype.card Q : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun h _ ↦ congrArg (F.q h * ·) ?_
        have hs := addChar_sum_eq (fun y : Q ↦ F.b y h) (F.b_zero_left h)
          (fun y₁ y₂ ↦ F.b_add_left' y₁ y₂ h)
        change ∑ y : Q, F.b y h = _ at hs
        rw [hs]; split_ifs with heq h0 h0
        · rfl
        · exfalso; exact h0 (F.b_nondeg h fun y ↦ by change F.b h y = 1; rw [F.b_symm]; exact heq y)
        · exfalso; subst h0; simp [F.b_zero_right] at heq
        · rfl
    _ = (Fintype.card Q : ℂ) := by simp [F.q_zero]

lemma card_mul_card_perp (H : AddSubgroup Q) :
    Fintype.card H * Fintype.card (F.perp H) = Fintype.card Q := by
  have hsum_x (x : Q) : (∑ h : H, F.b x h) * star (∑ h : H, F.b x h) =
      if x ∈ F.perp H then ((Fintype.card H : ℂ) ^ 2) else 0 := by
    have hs := addChar_sum_eq (fun h : H ↦ F.b x h) (F.b_zero_right x)
      (fun h₁ h₂ ↦ F.b_add_right x h₁ h₂)
    change ∑ h : H, F.b x h = _ at hs
    rw [hs]; split_ifs with hx hmem hmem
    · simp [sq]
    · exfalso; exact hmem fun h hh ↦ hx ⟨h, hh⟩
    · exfalso; exact hx fun ⟨h, hh⟩ ↦ hmem h hh
    · simp
  have hLHS : ∑ x : Q, (∑ h : H, F.b x h) * star (∑ h : H, F.b x h) =
      (Fintype.card (F.perp H) : ℂ) * (Fintype.card H : ℂ) ^ 2 := by
    simp_rw [hsum_x, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast; exact (Fintype.card_subtype (· ∈ F.perp H)).symm
  have hRHS : ∑ x : Q, (∑ h : H, F.b x h) * star (∑ h : H, F.b x h) =
      (Fintype.card H : ℂ) * (Fintype.card Q : ℂ) := by
    calc ∑ x : Q, (∑ h : H, F.b x h) * star (∑ h : H, F.b x h)
        = ∑ x : Q, ∑ h₁ : H, ∑ h₂ : H, F.b x (h₁.1 - h₂.1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h₁ _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
          rw [unit_complex_star_eq_inv (F.b_norm x h₂.1), sub_eq_add_neg, F.b_add_right, F.b_neg_right]
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ x : Q, F.b x (h₁.1 - h₂.1) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ h₁ : H, ∑ h₂ : H, if h₁ = h₂ then (Fintype.card Q : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
          have hs := addChar_sum_eq (fun x : Q ↦ F.b x (h₁.1 - h₂.1)) (F.b_zero_left _)
            (fun x₁ x₂ ↦ F.b_add_left' x₁ x₂ _)
          change ∑ x : Q, F.b x (h₁.1 - h₂.1) = _ at hs
          rw [hs]; split_ifs with heq h12 h12
          · rfl
          · exfalso; apply h12; ext; rw [← sub_eq_zero]
            exact F.b_nondeg _ fun y ↦ by change F.b (h₁.1 - h₂.1) y = 1; rw [F.b_symm]; exact heq y
          · exfalso; subst h12; simp [F.b_zero_right] at heq
          · rfl
      _ = (Fintype.card H : ℂ) * (Fintype.card Q : ℂ) := by simp
  have hH_pos : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hC : (Fintype.card H : ℂ) * (Fintype.card (F.perp H) : ℂ) = (Fintype.card Q : ℂ) :=
    mul_left_cancel₀ hH_pos (by linear_combination hLHS.symm.trans hRHS)
  exact_mod_cast hC

lemma perp_perp (H : AddSubgroup Q) : F.perp (F.perp H) = H := by
  have hle : H ≤ F.perp (F.perp H) := fun h hh y hy ↦ (F.b_symm h y).trans (hy h hh)
  have hcard : Fintype.card (F.perp (F.perp H)) = Fintype.card H := by
    have h1 := F.card_mul_card_perp H; have h2 := F.card_mul_card_perp (F.perp H)
    have hpos : 0 < Fintype.card (F.perp H) := Fintype.card_pos; nlinarith
  exact SetLike.coe_injective (Set.eq_of_subset_of_card_le hle (by simpa using hcard.le)).symm

def restrictSubgroup (K : AddSubgroup Q) (hK : ∀ x ∈ K, (∀ y ∈ K, F.b x y = 1) → x = 0) :
    FiniteQuadForm K where
  q x := F.q x.1; q_zero := F.q_zero; q_neg x := F.q_neg x.1; q_norm x := F.q_norm x.1
  b_add_left x₁ x₂ y := F.b_add_left' x₁.1 x₂.1 y.1
  b_nondeg x hx := Subtype.ext (hK x.1 x.2 fun y hy ↦ hx ⟨y, hy⟩)

lemma splitting_of_nondeg (K : AddSubgroup Q) (hK : ∀ x ∈ K, (∀ y ∈ K, F.b x y = 1) → x = 0) :
    (∑ x : Q, F.q x = (∑ u : K, F.q u.1) * (∑ v : F.perp K, F.q v.1)) ∧
      Fintype.card Q = Fintype.card K * Fintype.card (F.perp K) ∧
      (∀ x ∈ F.perp K, (∀ y ∈ F.perp K, F.b x y = 1) → x = 0) := by
  let φ : K × F.perp K →+ Q :=
    { toFun := fun p ↦ p.1.1 + p.2.1, map_zero' := add_zero 0
      map_add' := fun _ _ ↦ by simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]; abel }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left huv
    have hu0 : u = 0 := hK u hu fun y hy ↦ (hu_eq ▸ (F.perp K).neg_mem hv) y hy
    ext; exact hu0; rw [hu0, eq_comm, neg_eq_zero] at hu_eq; exact hu_eq
  have hcard_prod : Fintype.card (K × F.perp K) = Fintype.card Q := by
    rw [Fintype.card_prod]; exact F.card_mul_card_perp K
  have hcard : Fintype.card Q = Fintype.card K * Fintype.card (F.perp K) := by
    rw [← Fintype.card_prod]; exact hcard_prod.symm
  have hbij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_prod⟩
  have hsum : ∑ x : Q, F.q x = (∑ u : K, F.q u.1) * (∑ v : F.perp K, F.q v.1) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective φ hbij), Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change F.q (u.1 + v.1) = F.q u.1 * F.q v.1
    rw [F.q_add, F.b_symm u.1 v.1, v.2 u.1 u.2, mul_one]
  refine ⟨hsum, hcard, fun x hx hxy ↦ F.b_nondeg x fun y ↦ ?_⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := hbij.2 y
  change F.b x (u.1 + v.1) = 1
  rw [F.b_add_right, hx u.1 u.2, hxy v.1 v.2, one_mul]

lemma isotropic_quotient_reduction (H : AddSubgroup Q) (hH : ∀ h ∈ H, F.q h = 1) :
    let Hsub := H.addSubgroupOf (F.perp H); let Q' := F.perp H ⧸ Hsub
    ∃ (F' : FiniteQuadForm Q'),
      (∑ x : Q, F.q x = (Fintype.card H : ℂ) * ∑ x' : Q', F'.q x') ∧
        Fintype.card Q = Fintype.card H ^ 2 * Fintype.card Q' := by
  intro Hsub Q'
  have hH_le : H ≤ F.perp H := fun h₁ hh₁ h₂ hh₂ ↦ by
    have hq := F.q_add h₁ h₂
    rw [hH _ (H.add_mem hh₁ hh₂), hH h₁ hh₁, hH h₂ hh₂, one_mul, one_mul] at hq; exact hq.symm
  have hq_wd : ∀ (x₁ x₂ : F.perp H), QuotientAddGroup.leftRel Hsub x₁ x₂ → F.q x₁.1 = F.q x₂.1 := by
    intro x₁ x₂ hr
    have hmem : (-x₁ + x₂).1 ∈ H := (QuotientAddGroup.leftRel_apply.mp hr : (-x₁ + x₂) ∈ Hsub)
    rw [show x₂.1 = x₁.1 + (-x₁ + x₂).1 by simp, F.q_add, hH _ hmem, x₁.2 _ hmem, mul_one, mul_one]
  let hF' : FiniteQuadForm Q' :=
    { q := Quotient.lift (fun x : F.perp H ↦ F.q x.1) hq_wd, q_zero := F.q_zero
      q_neg := fun x ↦ by rcases QuotientAddGroup.mk_surjective x with ⟨a, rfl⟩; exact F.q_neg a.1
      q_norm := fun x ↦ by rcases QuotientAddGroup.mk_surjective x with ⟨a, rfl⟩; exact F.q_norm a.1
      b_add_left := fun x₁ x₂ y ↦ by
        rcases QuotientAddGroup.mk_surjective x₁ with ⟨a₁, rfl⟩
        rcases QuotientAddGroup.mk_surjective x₂ with ⟨a₂, rfl⟩
        rcases QuotientAddGroup.mk_surjective y with ⟨c, rfl⟩
        exact F.b_add_left' a₁.1 a₂.1 c.1
      b_nondeg := fun x hx ↦ by
        rcases QuotientAddGroup.mk_surjective x with ⟨a, rfl⟩
        have ha' : a.1 ∈ F.perp (F.perp H) := fun y hy ↦ hx (QuotientAddGroup.mk ⟨y, hy⟩)
        rw [F.perp_perp H] at ha'
        exact (QuotientAddGroup.eq_zero_iff (N := Hsub) a).mpr ha' }
  have hcardH_eq : Fintype.card Hsub = Fintype.card H :=
    Fintype.card_of_bijective (f := fun h : Hsub ↦ (⟨h.1.1, h.2⟩ : H))
      ⟨fun _ _ hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : H ↦ z.1) hab)),
       fun h ↦ ⟨⟨⟨h.1, hH_le h.2⟩, h.2⟩, rfl⟩⟩
  have hcard_mul : Fintype.card Q' * Fintype.card H = Fintype.card (F.perp H) := by
    rw [← hcardH_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Hsub).symm
  have hcard_tot : Fintype.card Q = Fintype.card H ^ 2 * Fintype.card Q' := by
    rw [← F.card_mul_card_perp H, ← hcard_mul]; ring
  have hsum_perp : ∑ x : F.perp H, F.q x.1 = (Fintype.card H : ℂ) * ∑ x' : Q', hF'.q x' := by
    have hq_fiber (x' : Q') : (∑ x ∈ (Finset.univ.filter fun x : F.perp H ↦
        (QuotientAddGroup.mk x : Q') = x'), F.q x.1) = (Fintype.card H : ℂ) * hF'.q x' := by
      rcases QuotientAddGroup.mk_surjective x' with ⟨a, rfl⟩
      have hsub : (Finset.univ.filter fun x : F.perp H ↦
          (QuotientAddGroup.mk x : Q') = QuotientAddGroup.mk a).card = Fintype.card H := by
        rw [← hcardH_eq]
        refine Finset.card_bij (fun x hx ↦ ⟨-a + x, by
            have hmem : -x + a ∈ Hsub := QuotientAddGroup.eq.mp (Finset.mem_filter.mp hx).2
            have heq : -(-x + a) = -a + x := by abel
            exact heq ▸ Hsub.neg_mem hmem⟩) (by simp)
          (fun _ _ _ _ h ↦ by apply_fun Subtype.val at h; simpa using h)
          fun h _ ↦ ⟨a + h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [QuotientAddGroup.eq]; simp⟩, by simp⟩
      have hconst : ∀ x ∈ Finset.univ.filter (fun x : F.perp H ↦
          (QuotientAddGroup.mk x : Q') = QuotientAddGroup.mk a), F.q x.1 = F.q a.1 := fun x hx ↦
        hq_wd x a (QuotientAddGroup.leftRel_apply.mpr (QuotientAddGroup.eq.mp (Finset.mem_filter.mp hx).2))
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hsub]; rfl
    calc ∑ x : F.perp H, F.q x.1
        = ∑ x' : Q', ∑ x ∈ Finset.univ.filter (fun x : F.perp H ↦ (QuotientAddGroup.mk x : Q') = x'),
            F.q x.1 := (Finset.sum_fiberwise Finset.univ (fun x : F.perp H ↦ (QuotientAddGroup.mk x : Q'))
            (fun x ↦ F.q x.1)).symm
      _ = ∑ x' : Q', (Fintype.card H : ℂ) * hF'.q x' := Finset.sum_congr rfl fun x' _ ↦ hq_fiber x'
      _ = (Fintype.card H : ℂ) * ∑ x' : Q', hF'.q x' := (Finset.mul_sum _ _ _).symm
  have hsum_Q : ∑ x : Q, F.q x = ∑ x : F.perp H, F.q x.1 := by
    have hinner (x : Q) : ∑ h : H, F.q (x + h.1) =
        if x ∈ F.perp H then (Fintype.card H : ℂ) * F.q x else 0 := by
      have hs : ∑ h : H, F.b x h.1 = if x ∈ F.perp H then (Fintype.card H : ℂ) else 0 := by
        have h0 := addChar_sum_eq (fun h : H ↦ F.b x h.1) (F.b_zero_right x)
          (fun h₁ h₂ ↦ F.b_add_right x h₁.1 h₂.1)
        change ∑ h : H, F.b x h.1 = _ at h0; rw [h0]; split_ifs with hx hm hm
        · simp
        · exfalso; exact hm fun h hh ↦ hx ⟨h, hh⟩
        · exfalso; exact hx fun ⟨h, hh⟩ ↦ hm h hh
        · simp
      calc ∑ h : H, F.q (x + h.1) = F.q x * ∑ h : H, F.b x h.1 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
              rw [F.q_add, hH h.1 h.2, mul_one]
        _ = _ := by rw [hs]; split_ifs <;> simp [mul_comm]
    have htot : (Fintype.card H : ℂ) * ∑ x : Q, F.q x = ∑ x : Q, ∑ h : H, F.q (x + h.1) := by
      rw [Finset.sum_comm]
      have hc (h : H) : ∑ x : Q, F.q (x + h.1) = ∑ x : Q, F.q x :=
        Finset.sum_equiv (Equiv.addRight h.1) (fun _ ↦ by simp) fun _ _ ↦ rfl
      simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum] at htot
    have hH0 : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsub : ∑ x : F.perp H, F.q x.1 =
        ∑ x ∈ Finset.univ.filter (fun x : Q ↦ x ∈ F.perp H), F.q x :=
      (Finset.sum_subtype (p := fun x : Q ↦ x ∈ F.perp H)
        (Finset.univ.filter (fun x : Q ↦ x ∈ F.perp H)) (fun _ ↦ by simp) F.q).symm
    have hmul : (Fintype.card H : ℂ) * ∑ x : Q, F.q x =
        (Fintype.card H : ℂ) * ∑ x : F.perp H, F.q x.1 :=
      htot.trans (congrArg ((Fintype.card H : ℂ) * ·) hsub.symm)
    exact mul_left_cancel₀ hH0 hmul
  exact ⟨hF', hsum_Q.trans hsum_perp, hcard_tot⟩

end FiniteCard

end FiniteQuadForm

end Lib.HilbertModularForms.Geometry.Engine
