module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Abstract Koszul Complex in an Abelian Category

1. Combinatorial index `KIdx d p := { I : Finset (Fin d) // I.card = p }` and Koszul signs
   `koszulSign I a := (-1) ^ (I.filter (· < a)).card`.
2. Abstract Koszul complex `absKoszulObj F d p := ⨁_{I : KIdx d p} F p` and differential
   `absKoszulDiff F c p` for any family of commuting contractions `c p i : F (p + 1) ⟶ F p` in an
   abelian category `C`, with `absKoszulDiff_comp = 0` and explicit contracting homotopy
   `absKoszulHtpy` whenever one `c · i₀` consists of isomorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Combinatorial Koszul Indices and Signs -/

/-- `p`-element subsets of `Fin d`. -/
abbrev KIdx (d p : ℕ) : Type := { I : Finset (Fin d) // I.card = p }

lemma card_KIdx (d p : ℕ) : Fintype.card (KIdx d p) = d.choose p := by
  let e : KIdx d p ≃ Finset.powersetCard p (Finset.univ : Finset (Fin d)) :=
    { toFun := fun I ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun I ↦ ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Position of `a` inside `I` (number of elements strictly less than `a`). -/
def koszulPos {d : ℕ} (I : Finset (Fin d)) (a : Fin d) : ℕ :=
  (I.filter (· < a)).card

/-- Koszul sign `(-1) ^ #{x ∈ I | x < a}`. -/
def koszulSign {d : ℕ} (I : Finset (Fin d)) (a : Fin d) : ℤ :=
  (-1 : ℤ) ^ koszulPos I a

lemma koszulSign_mul_self {d : ℕ} (I : Finset (Fin d)) (a : Fin d) :
    koszulSign I a * koszulSign I a = 1 := by
  simp [koszulSign, ← mul_pow]

lemma koszulPos_erase_of_lt {d : ℕ} {I : Finset (Fin d)} {a b : Fin d}
    (ha : a ∈ I) (hab : a < b) :
    koszulPos (I.erase a) b + 1 = koszulPos I b := by
  unfold koszulPos
  have heq : I.filter (· < b) = insert a ((I.erase a).filter (· < b)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro ⟨hxI, hxb⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr ⟨⟨hxa, hxI⟩, hxb⟩
    · rintro (rfl | ⟨⟨_, hxI⟩, hxb⟩)
      · exact ⟨ha, hab⟩
      · exact ⟨hxI, hxb⟩
  have hna : a ∉ (I.erase a).filter (· < b) := by simp
  rw [heq, Finset.card_insert_of_notMem hna]

lemma koszulPos_erase_of_gt {d : ℕ} {I : Finset (Fin d)} {a b : Fin d} (hab : b < a) :
    koszulPos (I.erase a) b = koszulPos I b := by
  unfold koszulPos
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hxI⟩, hxb⟩ ↦ ⟨hxI, hxb⟩, fun ⟨hxI, hxb⟩ ↦ ⟨⟨ne_of_lt (lt_trans hxb hab), hxI⟩, hxb⟩⟩

lemma koszulSign_erase_add {d : ℕ} {I : Finset (Fin d)} {a b : Fin d}
    (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
    koszulSign I a * koszulSign (I.erase a) b + koszulSign I b * koszulSign (I.erase b) a = 0 := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · have h1 := koszulPos_erase_of_lt ha hab
    have h2 := koszulPos_erase_of_gt (I := I) hab
    unfold koszulSign; rw [← h1, h2, pow_succ]; ring
  · have h1 := koszulPos_erase_of_lt hb hba
    have h2 := koszulPos_erase_of_gt (I := I) hba
    unfold koszulSign; rw [← h1, h2, pow_succ]; ring

lemma koszulSign_insert_add {d : ℕ} {J : Finset (Fin d)} {i₀ a : Fin d}
    (hi₀ : i₀ ∉ J) (ha : a ∈ J) :
    koszulSign (insert i₀ J) i₀ * koszulSign (insert i₀ J) a +
      koszulSign J a * koszulSign (insert i₀ (J.erase a)) i₀ = 0 := by
  have hne : i₀ ≠ a := fun h ↦ hi₀ (h ▸ ha)
  have h0 := koszulSign_erase_add (I := insert i₀ J) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem ha) hne
  have he1 : (insert i₀ J).erase i₀ = J := Finset.erase_insert hi₀
  have he2 : (insert i₀ J).erase a = insert i₀ (J.erase a) := Finset.erase_insert_of_ne hne
  rw [he1, he2] at h0
  let x := koszulSign (insert i₀ J) i₀
  let y := koszulSign J a
  let z := koszulSign (insert i₀ J) a
  let w := koszulSign (insert i₀ (J.erase a)) i₀
  have hx : x * x = 1 := koszulSign_mul_self _ _
  have hw : w * w = 1 := koszulSign_mul_self _ _
  have hmul : (x * z + y * w) * (x * w) = 0 := by
    calc (x * z + y * w) * (x * w) = (x * x) * (z * w) + (w * w) * (x * y) := by ring
      _ = x * y + z * w := by rw [hx, hw]; ring
      _ = 0 := h0
  have hxw : x * w ≠ 0 := fun h ↦ zero_ne_one (by
    have h1 : (x * w) * (x * w) = (x * x) * (w * w) := by ring
    rw [h, zero_mul, hx, hw, mul_one] at h1; exact h1)
  exact (mul_eq_zero.mp hmul).resolve_right hxw

/-! ### 2. Abstract Koszul Complex in an Abelian Category -/

section Abstract

variable {C : Type*} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]

/-- Term `p` of the abstract Koszul complex `⨁_{I : KIdx d p} F p`. -/
abbrev absKoszulObj (F : ℕ → C) (d p : ℕ) : C :=
  ⨁ (fun _ : KIdx d p ↦ F p)

/-- Differential `d_p : ⨁_{I : KIdx d (p+1)} F (p+1) ⟶ ⨁_{J : KIdx d p} F p`. -/
def absKoszulDiff {d : ℕ} (F : ℕ → C) (c : ∀ p, Fin d → (F (p + 1) ⟶ F p)) (p : ℕ) :
    absKoszulObj F d (p + 1) ⟶ absKoszulObj F d p :=
  biproduct.desc fun I : KIdx d (p + 1) ↦
    ∑ a : Fin d, if ha : a ∈ I.1 then
      koszulSign I.1 a • (c p a ≫ biproduct.ι (fun _ : KIdx d p ↦ F p)
        ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; omega⟩)
    else 0

lemma ι_absKoszulDiff_π {d : ℕ} (F : ℕ → C) (c : ∀ p, Fin d → (F (p + 1) ⟶ F p)) (p : ℕ)
    (I : KIdx d (p + 1)) (J : KIdx d p) :
    biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1)) I ≫ absKoszulDiff F c p ≫
        biproduct.π (fun _ : KIdx d p ↦ F p) J =
      ∑ a : Fin d, if a ∈ I.1 ∧ I.1.erase a = J.1 then
        koszulSign I.1 a • c p a
      else 0 := by
  rw [← Category.assoc, absKoszulDiff, biproduct.ι_desc, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ I.1
  · rw [dite_eq_left_of_eq_true (eq_true ha), Preadditive.zsmul_comp, Category.assoc]
    by_cases hJ : I.1.erase a = J.1
    · have hsub : (⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; omega⟩ : KIdx d p) = J :=
        Subtype.ext hJ
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hJ⟩), hsub, biproduct.ι_π_self, Category.comp_id]
    · have hne : (⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; omega⟩ : KIdx d p) ≠ J :=
        fun h ↦ hJ (congrArg Subtype.val h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hJ h.2)), biproduct.ι_π_ne _ hne, comp_zero, smul_zero]
  · simp [ha]

/-- `d_{p+1} ≫ d_p = 0` whenever contractions commute. -/
theorem absKoszulDiff_comp {d : ℕ} (F : ℕ → C) (c : ∀ p, Fin d → (F (p + 1) ⟶ F p))
    (hcomm : ∀ p i j, c (p + 1) i ≫ c p j = c (p + 1) j ≫ c p i) (p : ℕ) :
    absKoszulDiff F c (p + 1) ≫ absKoszulDiff F c p = 0 := by
  apply biproduct.hom_ext'; intro I
  apply biproduct.hom_ext; intro K
  rw [comp_zero, zero_comp, ← Category.assoc, absKoszulDiff, biproduct.ι_desc,
    Preadditive.sum_comp, Preadditive.sum_comp]
  have hrew : (∑ a : Fin d, (if ha : a ∈ I.1 then
      koszulSign I.1 a • (c (p + 1) a ≫ biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1))
        ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; omega⟩) else 0) ≫
      absKoszulDiff F c p ≫ biproduct.π (fun _ : KIdx d p ↦ F p) K) =
      ∑ a : Fin d, ∑ b : Fin d,
        if a ∈ I.1 ∧ b ∈ I.1 ∧ a ≠ b ∧ (I.1.erase a).erase b = K.1 then
          (koszulSign I.1 a * koszulSign (I.1.erase a) b) • (c (p + 1) a ≫ c p b)
        else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ I.1
    · rw [dite_eq_left_of_eq_true (eq_true ha), Preadditive.zsmul_comp, Category.assoc,
        ι_absKoszulDiff_π, Preadditive.comp_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ∈ I.1.erase a ∧ (I.1.erase a).erase b = K.1
      · have hcond : a ∈ I.1 ∧ b ∈ I.1 ∧ a ≠ b ∧ (I.1.erase a).erase b = K.1 :=
          ⟨ha, (Finset.mem_erase.mp hb.1).2, (Finset.mem_erase.mp hb.1).1.symm, hb.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hcond),
          Preadditive.comp_zsmul, smul_smul]
      · have hnc : ¬(a ∈ I.1 ∧ b ∈ I.1 ∧ a ≠ b ∧ (I.1.erase a).erase b = K.1) := fun h ↦
          hb ⟨Finset.mem_erase.mpr ⟨h.2.2.1.symm, h.2.1⟩, h.2.2.2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hnc),
          comp_zero, smul_zero]
    · simp only [ha, ↓reduceDIte, zero_comp, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hrew' : (∑ a : Fin d, ((if ha : a ∈ I.1 then
      koszulSign I.1 a • (c (p + 1) a ≫ biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1))
        ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; omega⟩) else 0) ≫
      absKoszulDiff F c p) ≫ biproduct.π (fun _ : KIdx d p ↦ F p) K) =
      ∑ a : Fin d, ∑ b : Fin d,
        if a ∈ I.1 ∧ b ∈ I.1 ∧ a ≠ b ∧ (I.1.erase a).erase b = K.1 then
          (koszulSign I.1 a * koszulSign (I.1.erase a) b) • (c (p + 1) a ≫ c p b)
        else 0 := by
    simp only [Category.assoc]; exact hrew
  rw [hrew']
  let g : Fin d × Fin d → (F (p + 2) ⟶ F p) := fun ab ↦
    if ab.1 ∈ I.1 ∧ ab.2 ∈ I.1 ∧ ab.1 ≠ ab.2 ∧ (I.1.erase ab.1).erase ab.2 = K.1 then
      (koszulSign I.1 ab.1 * koszulSign (I.1.erase ab.1) ab.2) • (c (p + 1) ab.1 ≫ c p ab.2)
    else 0
  change ∑ a : Fin d, ∑ b : Fin d, g (a, b) = 0
  rw [← Fintype.sum_prod_type']
  have hpair : ∑ x : Fin d × Fin d, g x =
      ∑ x ∈ Finset.univ.filter (fun ab : Fin d × Fin d ↦ ab.1 < ab.2),
        (g x + g (Prod.swap x)) := by
    have hdiag : ∀ x : Fin d × Fin d, x.1 = x.2 → g x = 0 := fun ⟨a, b⟩ h ↦ by
      dsimp only at h; subst h; simp [g]
    have hpart : (Finset.univ : Finset (Fin d × Fin d)) =
        Finset.univ.filter (fun ab ↦ ab.1 < ab.2) ∪
        (Finset.univ.filter (fun ab ↦ ab.2 < ab.1) ∪ Finset.univ.filter (fun ab ↦ ab.1 = ab.2)) := by
      ext ⟨a, b⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hd1 : Disjoint (Finset.univ.filter (fun ab : Fin d × Fin d ↦ ab.1 < ab.2))
        (Finset.univ.filter (fun ab ↦ ab.2 < ab.1) ∪ Finset.univ.filter (fun ab ↦ ab.1 = ab.2)) := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hd2 : Disjoint (Finset.univ.filter (fun ab : Fin d × Fin d ↦ ab.2 < ab.1))
        (Finset.univ.filter (fun ab ↦ ab.1 = ab.2)) := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2,
      Finset.sum_eq_zero (fun x hx ↦ hdiag x (Finset.mem_filter.mp hx).2), add_zero,
      Finset.sum_add_distrib]
    congr 1
    refine (Finset.sum_bij (fun x _ ↦ Prod.swap x)
      (fun ⟨a, b⟩ h ↦ by simp only [Finset.mem_filter, Prod.swap] at h ⊢; exact ⟨Finset.mem_univ _, h.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨a, b⟩ h ↦ ⟨(b, a), by simp only [Finset.mem_filter] at h ⊢; exact ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hpair]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
  simp only [g, Prod.swap]
  by_cases h : a ∈ I.1 ∧ b ∈ I.1 ∧ a ≠ b ∧ (I.1.erase a).erase b = K.1
  · have h' : b ∈ I.1 ∧ a ∈ I.1 ∧ b ≠ a ∧ (I.1.erase b).erase a = K.1 :=
      ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.erase_right_comm]; exact h.2.2.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h'), hcomm p b a,
      ← add_smul, koszulSign_erase_add h.1 h.2.1 h.2.2.1, zero_smul]
  · have h' : ¬(b ∈ I.1 ∧ a ∈ I.1 ∧ b ≠ a ∧ (I.1.erase b).erase a = K.1) := fun h' ↦
      h ⟨h'.2.1, h'.1, h'.2.2.1.symm, by rw [Finset.erase_right_comm]; exact h'.2.2.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'), add_zero]

/-- Contracting homotopy `h_p : K_p ⟶ K_{p+1}` when `c · i₀` consists of isomorphisms. -/
def absKoszulHtpy {d : ℕ} (F : ℕ → C) (c : ∀ p, Fin d → (F (p + 1) ⟶ F p))
    (i₀ : Fin d) (hiso : ∀ p, IsIso (c p i₀)) (p : ℕ) :
    absKoszulObj F d p ⟶ absKoszulObj F d (p + 1) :=
  biproduct.desc fun J : KIdx d p ↦
    if hi : i₀ ∈ J.1 then 0
    else koszulSign (insert i₀ J.1) i₀ •
      ((@asIso _ _ _ _ (c p i₀) (hiso p)).inv ≫
        biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1))
          ⟨insert i₀ J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩)

lemma absKoszulHtpy_zero_comp_diff {d : ℕ} (F : ℕ → C) (c : ∀ p, Fin d → (F (p + 1) ⟶ F p))
    (i₀ : Fin d) (hiso : ∀ p, IsIso (c p i₀)) :
    absKoszulHtpy F c i₀ hiso 0 ≫ absKoszulDiff F c 0 = 𝟙 (absKoszulObj F d 0) := by
  apply biproduct.hom_ext'; intro J; apply biproduct.hom_ext; intro K
  have hJ : J.1 = ∅ := Finset.card_eq_zero.mp J.2
  have hK : K.1 = ∅ := Finset.card_eq_zero.mp K.2
  have hJK : J = K := Subtype.ext (hJ.trans hK.symm)
  subst hJK
  have hi : i₀ ∉ J.1 := by rw [hJ]; simp
  rw [Category.comp_id, ← Category.assoc, absKoszulHtpy, biproduct.ι_desc]
  simp only [hi, ↓reduceDIte, Preadditive.zsmul_comp, Category.assoc]
  rw [ι_absKoszulDiff_π, biproduct.ι_π_self]
  have hsum : (∑ a : Fin d, if a ∈ insert i₀ J.1 ∧ (insert i₀ J.1).erase a = J.1 then
      koszulSign (insert i₀ J.1) a • c 0 a else 0) =
      koszulSign (insert i₀ J.1) i₀ • c 0 i₀ := by
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Finset.mem_insert_self _ _, Finset.erase_insert hi⟩)]
    · intro a _ hne
      have hna : a ∉ insert i₀ J.1 := by rw [hJ]; simp [hne]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hna h.1))]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum, Preadditive.comp_zsmul, smul_smul, koszulSign_mul_self, one_zsmul]
  exact (@asIso _ _ _ _ (c 0 i₀) (hiso 0)).inv_hom_id

lemma absKoszulHtpy_succ_comp_diff_add {d : ℕ} (F : ℕ → C)
    (c : ∀ p, Fin d → (F (p + 1) ⟶ F p))
    (hcomm : ∀ p i j, c (p + 1) i ≫ c p j = c (p + 1) j ≫ c p i)
    (i₀ : Fin d) (hiso : ∀ p, IsIso (c p i₀)) (p : ℕ) :
    absKoszulHtpy F c i₀ hiso (p + 1) ≫ absKoszulDiff F c (p + 1) +
      absKoszulDiff F c p ≫ absKoszulHtpy F c i₀ hiso p =
      𝟙 (absKoszulObj F d (p + 1)) := by
  let γ (k : ℕ) := @asIso _ _ _ _ (c k i₀) (hiso k)
  have hinv_comm (a : Fin d) : (γ (p + 1)).inv ≫ c (p + 1) a = c p a ≫ (γ p).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    change c (p + 1) a = (c (p + 1) i₀ ≫ c p a) ≫ (γ p).inv
    rw [hcomm p i₀ a]
    change c (p + 1) a = (c (p + 1) a ≫ (γ p).hom) ≫ (γ p).inv
    rw [Category.assoc, (γ p).hom_inv_id, Category.comp_id]
  apply biproduct.hom_ext'; intro J; apply biproduct.hom_ext; intro K
  rw [Category.comp_id, Preadditive.comp_add, Preadditive.add_comp]
  by_cases hiJ : i₀ ∈ J.1
  · have ht1 : biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1)) J ≫
        absKoszulHtpy F c i₀ hiso (p + 1) ≫ absKoszulDiff F c (p + 1) ≫
        biproduct.π (fun _ : KIdx d (p + 1) ↦ F (p + 1)) K = 0 := by
      rw [← Category.assoc, absKoszulHtpy, biproduct.ι_desc]
      simp [hiJ]
    have ht2 : biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1)) J ≫
        absKoszulDiff F c p ≫ absKoszulHtpy F c i₀ hiso p ≫
        biproduct.π (fun _ : KIdx d (p + 1) ↦ F (p + 1)) K =
        biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1)) J ≫
          biproduct.π (fun _ : KIdx d (p + 1) ↦ F (p + 1)) K := by
      rw [← Category.assoc, absKoszulDiff, biproduct.ι_desc, Preadditive.sum_comp,
        Finset.sum_eq_single i₀]
      · rw [dite_eq_left_of_eq_true (eq_true hiJ), Preadditive.zsmul_comp, Category.assoc,
          ← Category.assoc (biproduct.ι _ _), absKoszulHtpy, biproduct.ι_desc,
          dite_eq_right_of_eq_false (eq_false (Finset.notMem_erase i₀ J.1)),
          show (⟨insert i₀ (J.1.erase i₀), by
              rw [Finset.card_insert_of_notMem (Finset.notMem_erase i₀ J.1),
                Finset.card_erase_of_mem hiJ, J.2]; omega⟩ : KIdx d (p + 1)) = J from
            Subtype.ext (Finset.insert_erase hiJ),
          Finset.insert_erase hiJ, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
          koszulSign_mul_self, one_zsmul, ← Category.assoc (c p i₀), ← Category.assoc (c p i₀)]
        have hhom : c p i₀ ≫ (γ p).inv = 𝟙 (F (p + 1)) := (γ p).hom_inv_id
        rw [hhom, Category.id_comp]
      · intro a _ hne
        by_cases ha : a ∈ J.1
        · rw [dite_eq_left_of_eq_true (eq_true ha), Preadditive.zsmul_comp, Category.assoc,
            ← Category.assoc (biproduct.ι _ _), absKoszulHtpy, biproduct.ι_desc]
          simp [Finset.mem_erase.mpr ⟨hne.symm, hiJ⟩]
        · simp [ha]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    simp only [Category.assoc]
    rw [ht1, ht2, zero_add]
  · simp only [Category.assoc]
    have ht1 : biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1)) J ≫
        absKoszulHtpy F c i₀ hiso (p + 1) ≫ absKoszulDiff F c (p + 1) ≫
        biproduct.π (fun _ : KIdx d (p + 1) ↦ F (p + 1)) K =
        ∑ a : Fin d, if a ∈ insert i₀ J.1 ∧ (insert i₀ J.1).erase a = K.1 then
          (koszulSign (insert i₀ J.1) i₀ * koszulSign (insert i₀ J.1) a) •
            ((γ (p + 1)).inv ≫ c (p + 1) a)
        else 0 := by
      rw [← Category.assoc, absKoszulHtpy, biproduct.ι_desc,
        dite_eq_right_of_eq_false (eq_false hiJ), Preadditive.zsmul_comp, Category.assoc,
        ι_absKoszulDiff_π, Preadditive.comp_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : a ∈ insert i₀ J.1 ∧ (insert i₀ J.1).erase a = K.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
          Preadditive.comp_zsmul, smul_smul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
          comp_zero, smul_zero]
    have ht2 : biproduct.ι (fun _ : KIdx d (p + 1) ↦ F (p + 1)) J ≫
        absKoszulDiff F c p ≫ absKoszulHtpy F c i₀ hiso p ≫
        biproduct.π (fun _ : KIdx d (p + 1) ↦ F (p + 1)) K =
        ∑ a : Fin d, if a ∈ J.1 ∧ insert i₀ (J.1.erase a) = K.1 then
          (koszulSign J.1 a * koszulSign (insert i₀ (J.1.erase a)) i₀) • (c p a ≫ (γ p).inv)
        else 0 := by
      rw [← Category.assoc, absKoszulDiff, biproduct.ι_desc, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ J.1
      · have hni : i₀ ∉ J.1.erase a := fun h ↦ hiJ (Finset.mem_of_mem_erase h)
        rw [dite_eq_left_of_eq_true (eq_true ha), Preadditive.zsmul_comp, Category.assoc,
          ← Category.assoc (biproduct.ι _ _), absKoszulHtpy, biproduct.ι_desc,
          dite_eq_right_of_eq_false (eq_false hni), Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          smul_smul, Category.assoc, ← Category.assoc (c p a)]
        by_cases hK : insert i₀ (J.1.erase a) = K.1
        · have hsub : (⟨insert i₀ (J.1.erase a), by
              rw [Finset.card_insert_of_notMem hni, Finset.card_erase_of_mem ha, J.2]; omega⟩ :
              KIdx d (p + 1)) = K := Subtype.ext hK
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ha, hK⟩), hsub, biproduct.ι_π_self, Category.comp_id]
        · have hne : (⟨insert i₀ (J.1.erase a), by
              rw [Finset.card_insert_of_notMem hni, Finset.card_erase_of_mem ha, J.2]; omega⟩ :
              KIdx d (p + 1)) ≠ K := fun h ↦ hK (congrArg Subtype.val h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hK h.2)), biproduct.ι_π_ne _ hne,
            comp_zero, smul_zero]
      · simp only [ha, ↓reduceDIte, zero_comp, false_and, ↓reduceIte]
    rw [ht1, ht2, ← Finset.sum_add_distrib, Finset.sum_eq_single i₀]
    · have hna : ¬(i₀ ∈ J.1 ∧ insert i₀ (J.1.erase i₀) = K.1) := fun h ↦ hiJ h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hna), add_zero]
      by_cases hJK : J = K
      · subst hJK
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Finset.mem_insert_self _ _, Finset.erase_insert hiJ⟩),
          koszulSign_mul_self, one_zsmul, biproduct.ι_π_self]
        exact (γ (p + 1)).inv_hom_id
      · have hne : (insert i₀ J.1).erase i₀ ≠ K.1 := by
          rw [Finset.erase_insert hiJ]; exact fun h ↦ hJK (Subtype.ext h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hne h.2)), biproduct.ι_π_ne _ hJK]
    · intro a _ hne
      have heq : (insert i₀ J.1).erase a = insert i₀ (J.1.erase a) :=
        Finset.erase_insert_of_ne hne.symm
      by_cases h : a ∈ J.1 ∧ insert i₀ (J.1.erase a) = K.1
      · have h1 : a ∈ insert i₀ J.1 ∧ (insert i₀ J.1).erase a = K.1 :=
          ⟨Finset.mem_insert_of_mem h.1, heq.trans h.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h), hinv_comm a,
          ← add_smul, koszulSign_insert_add hiJ h.1, zero_smul]
      · have h1 : ¬(a ∈ insert i₀ J.1 ∧ (insert i₀ J.1).erase a = K.1) := fun h1 ↦
          h ⟨(Finset.mem_insert.mp h1.1).resolve_left hne, heq.symm.trans h1.2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h), add_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h

end Abstract

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
