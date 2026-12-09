module

public import Lib.HilbertModularForms.Geometry.Crystalline.CechDeRham
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.Data.Finset.Inversions
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.TotalComplex.UpNat

/-!
# Functorial Pullback on Ordered Čech–de Rham Cohomology

Constructs `cechDeRhamBicomplexPullback` and `deRhamPullback` along `f : X ⟶ Y` over `Spec R`
for any cover refinement `τ : Fin M → Fin N` (using `Tuple.sort` + `(-1)^(inversions)` sign,
without monotonicity), proves refinement invariance, and defines canonical `deRhamPullbackHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma tupleOpen_le_preimage_sorted {X Y : Scheme.{u}} (f : X ⟶ Y) {N M : ℕ}
    (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) {p : ℕ} (σ : OrderedTuple M p) (h : Function.Injective (τ ∘ σ.1)) :
    tupleOpen V σ ≤ f ⁻¹ᵁ tupleOpen U ⟨(τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1), Tuple.strictMono_comp_sort h⟩ := by
  classical
  have key : ∀ s : Finset (Fin (p + 1)), tupleOpen V σ ≤ f ⁻¹ᵁ s.inf (fun i ↦ U (((τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1)) i)) := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.inf_insert]
      exact le_inf (le_trans (Finset.inf_le (Finset.mem_univ (Tuple.sort (τ ∘ σ.1) a))) (hτ (σ.1 (Tuple.sort (τ ∘ σ.1) a)))) ih
  exact key Finset.univ

def cechDeRhamColPullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) (p : ℕ) : cechDeRhamCol R Y U p ⟶ cechDeRhamCol R X V p :=
  Pi.lift fun σ ↦ by
    classical
    exact if h : Function.Injective (τ ∘ σ.1) then
      (-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card •
        (Pi.π (fun η : OrderedTuple N p ↦ affineDeRhamComplex R Y (tupleOpen U η))
            ⟨(τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1), Tuple.strictMono_comp_sort h⟩ ≫
          affineDeRhamPullback R f (tupleOpen_le_preimage_sorted f U V τ hτ σ h))
    else 0

private lemma affineDeRhamPullback_comp_restriction (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {V : Y.Opens} {U U' : X.Opens} (h₁ : U ≤ f ⁻¹ᵁ V) (h₂ : U' ≤ U) :
    affineDeRhamPullback R f h₁ ≫ affineDeRhamRestriction R X h₂ =
      affineDeRhamPullback R f (h₂.trans h₁) := by
  let := sectionsAlgebraOver R Y V
  let := sectionsAlgebraOver R X U
  let := sectionsAlgebraOver R X U'
  have h : sectionsPullbackAlgHom R f (h₂.trans h₁) =
      (sectionsResAlgHom R X h₂).comp (sectionsPullbackAlgHom R f h₁) := by
    ext x
    change (f.appLE V U' (h₂.trans h₁)).hom x =
      (f.appLE V U h₁ ≫ X.presheaf.map (homOfLE h₂).op).hom x
    rw [Scheme.Hom.appLE_map]
  simp [affineDeRhamPullback, affineDeRhamRestriction, h]; rfl

private lemma affineDeRhamRestriction_comp_pullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {V V' : Y.Opens} {U : X.Opens} (h₁ : V' ≤ V) (h₂ : U ≤ f ⁻¹ᵁ V') :
    affineDeRhamRestriction R Y h₁ ≫ affineDeRhamPullback R f h₂ =
      affineDeRhamPullback R f (h₂.trans ((TopologicalSpace.Opens.map f.base).monotone h₁)) := by
  let := sectionsAlgebraOver R Y V
  let := sectionsAlgebraOver R Y V'
  let := sectionsAlgebraOver R X U
  have h : sectionsPullbackAlgHom R f (h₂.trans ((TopologicalSpace.Opens.map f.base).monotone h₁)) =
      (sectionsPullbackAlgHom R f h₂).comp (sectionsResAlgHom R Y h₁) := by
    ext x
    change (f.appLE V U _).hom x =
      (Y.presheaf.map (homOfLE h₁).op ≫ f.appLE V' U h₂).hom x
    rw [Scheme.Hom.map_appLE]
  simp [affineDeRhamPullback, affineDeRhamRestriction, h]; rfl

private def dpπ (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) {p : ℕ} (σ : OrderedTuple N p) :
    cechDeRhamCol R X U p ⟶ affineDeRhamComplex R X (tupleOpen U σ) := Pi.π _ σ

private lemma dpCol_ext {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N p : ℕ} (U : Fin N → X.Opens) {W : CochainComplex (ModuleCat.{u} R) ℕ}
    {f g : W ⟶ cechDeRhamCol R X U p}
    (h : ∀ σ : OrderedTuple N p, f ≫ dpπ R X U σ = g ≫ dpπ R X U σ) : f = g :=
  Pi.hom_ext _ _ h

private lemma dpDelta_π (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (p : ℕ) (σ : OrderedTuple N (p + 1)) :
    cechDeRhamDelta R X U p ≫ dpπ R X U σ =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        (dpπ R X U (tupleFace σ i) ≫ affineDeRhamRestriction R X (tupleOpen_le_tupleFace U σ i)) :=
  Pi.lift_comp_π _ _

private lemma dpColPullback_π (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) (p : ℕ) (σ : OrderedTuple M p) :
    cechDeRhamColPullback R f U V τ hτ p ≫ dpπ R X V σ =
      if h : Function.Injective (τ ∘ σ.1) then
        (-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card •
          (dpπ R Y U ⟨(τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1), Tuple.strictMono_comp_sort h⟩ ≫
            affineDeRhamPullback R f (tupleOpen_le_preimage_sorted f U V τ hτ σ h))
      else 0 := by
  classical exact Pi.lift_comp_π _ _

private lemma affineDeRhamPullback_congr_target {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N p : ℕ} (U : Fin N → Y.Opens) {V : X.Opens} {η₁ η₂ : OrderedTuple N p} (hη : η₁ = η₂)
    (h₁ : V ≤ f ⁻¹ᵁ tupleOpen U η₁) (h₂ : V ≤ f ⁻¹ᵁ tupleOpen U η₂) :
    dpπ R Y U η₁ ≫ affineDeRhamPullback R f h₁ = dpπ R Y U η₂ ≫ affineDeRhamPullback R f h₂ := by
  subst hη; rfl

theorem cechDeRhamColPullback_comm_delta (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) (p : ℕ) :
    cechDeRhamColPullback R f U V τ hτ p ≫ cechDeRhamDelta R X V p =
      cechDeRhamDelta R Y U p ≫ cechDeRhamColPullback R f U V τ hτ (p + 1) := by
  classical
  refine dpCol_ext V fun σ ↦ ?_
  let b : Fin (p + 2) → Fin N := τ ∘ σ.1
  rw [Category.assoc, dpDelta_π, Preadditive.comp_sum]
  have lhs_eq :
      (∑ i : Fin (p + 2), cechDeRhamColPullback R f U V τ hτ p ≫
          ((-1 : ℤ) ^ (i : ℕ) •
            (dpπ R X V (tupleFace σ i) ≫
              affineDeRhamRestriction R X (tupleOpen_le_tupleFace V σ i)))) =
        ∑ i : Fin (p + 2), if hi : Function.Injective (b ∘ i.succAbove) then
          ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i.succAbove)).card) •
            (dpπ R Y U ⟨(b ∘ i.succAbove) ∘ Tuple.sort (b ∘ i.succAbove),
                Tuple.strictMono_comp_sort hi⟩ ≫
              affineDeRhamPullback R f
                ((tupleOpen_le_tupleFace V σ i).trans
                  (tupleOpen_le_preimage_sorted f U V τ hτ (tupleFace σ i) hi)))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.comp_zsmul, ← Category.assoc, dpColPullback_π]
    by_cases hi : Function.Injective (b ∘ i.succAbove)
    · have hi' : Function.Injective (τ ∘ (tupleFace σ i).1) := hi
      conv_lhs =>
        rw [dite_eq_left_of_eq_true (eq_true hi'), Preadditive.zsmul_comp, smul_smul,
          Category.assoc, affineDeRhamPullback_comp_restriction]
      conv_rhs => rw [dite_eq_left_of_eq_true (eq_true hi)]
      rfl
    · have hi' : ¬ Function.Injective (τ ∘ (tupleFace σ i).1) := hi
      conv_lhs => rw [dite_eq_right_of_eq_false (eq_false hi'), zero_comp, smul_zero]
      conv_rhs => rw [dite_eq_right_of_eq_false (eq_false hi)]
  rw [lhs_eq, Category.assoc, dpColPullback_π]
  by_cases hb : Function.Injective b
  · have hb' : Function.Injective (τ ∘ σ.1) := hb
    rw [dite_eq_left_of_eq_true (eq_true hb')]
    let η : OrderedTuple N (p + 1) := ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩
    rw [Preadditive.comp_zsmul, ← Category.assoc, dpDelta_π, Preadditive.sum_comp, Finset.smul_sum]
    conv_rhs => rw [← (Tuple.sort b).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Function.Injective (b ∘ i.succAbove) := hb.comp (Fin.succAbove_right_injective)
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    simp only [Preadditive.zsmul_comp, Category.assoc, smul_smul]
    rw [affineDeRhamRestriction_comp_pullback]
    have hface :
        (⟨(b ∘ i.succAbove) ∘ Tuple.sort (b ∘ i.succAbove), Tuple.strictMono_comp_sort hi⟩ :
          OrderedTuple N p) = tupleFace η ((Tuple.sort b).symm i) :=
      Subtype.ext (Tuple.comp_succAbove_comp_sort (b := b) i)
    have hsign := Finset.neg_one_pow_card_univ_inversions_comp_succAbove (R := ℤ) b i
    have hempty : Finset.univ.filter (fun j ↦ j < i ∧ b j = b i) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hlt heq; exact hlt.ne (hb heq)
    rw [hempty, Finset.card_empty, pow_zero, mul_one, ← Tuple.val_sort_symm_apply hb i, pow_add]
      at hsign
    have hpow : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i.succAbove)).card =
        (-1 : ℤ) ^ (Finset.univ.inversions b).card * (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) := by
      have hsq : (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) * (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i.succAbove)).card
          = ((-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) * (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ)) *
              ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i.succAbove)).card) := by
            rw [hsq, one_mul]
        _ = (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) *
              (((-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) * (-1 : ℤ) ^ (i : ℕ)) *
                (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i.succAbove)).card) := by ring
        _ = (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions b).card := by
            rw [← hsign]
        _ = (-1 : ℤ) ^ (Finset.univ.inversions b).card * (-1 : ℤ) ^ ((Tuple.sort b).symm i : ℕ) :=
            mul_comm _ _
    rw [hpow]
    exact congrArg (_ • ·) (affineDeRhamPullback_congr_target f U hface _ _)
  · have hb' : ¬ Function.Injective (τ ∘ σ.1) := hb
    rw [dite_eq_right_of_eq_false (eq_false hb'), comp_zero]
    rw [Function.not_injective_iff] at hb
    rcases hb with ⟨a₁, a₂, heq, hne⟩
    obtain ⟨i₁, i₂, hij, hlt⟩ : ∃ i₁ i₂ : Fin (p + 2), b i₁ = b i₂ ∧ i₁ < i₂ := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a₁, a₂, heq, h⟩
      · exact ⟨a₂, a₁, heq.symm, h⟩
    have hzero : ∀ i : Fin (p + 2), i ≠ i₁ → i ≠ i₂ →
        ¬ Function.Injective (b ∘ i.succAbove) := by
      intro i hi₁ hi₂ hinj
      obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hi₁.symm
      obtain ⟨j₂, hj₂⟩ := Fin.exists_succAbove_eq hi₂.symm
      have hjne : j₁ ≠ j₂ := fun h ↦ hlt.ne (by rw [← hj₁, ← hj₂, h])
      exact hjne (hinj (by simp [hj₁, hj₂, hij]))
    rw [Fintype.sum_eq_add i₁ i₂ hlt.ne (fun i ⟨hi₁, hi₂⟩ ↦
      dite_eq_right_of_eq_false (eq_false (hzero i hi₁ hi₂)))]
    have hrange : Set.range (b ∘ i₁.succAbove) = Set.range (b ∘ i₂.succAbove) := by
      ext y; simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨j, rfl⟩
        rcases eq_or_ne (i₁.succAbove j) i₂ with h | h
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hlt.ne
          exact ⟨k, by rw [hk, h, hij]⟩
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
          exact ⟨k, by rw [hk]⟩
      · rintro ⟨j, rfl⟩
        rcases eq_or_ne (i₂.succAbove j) i₁ with h | h
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hlt.ne'
          exact ⟨k, by rw [hk, h, hij]⟩
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h
          exact ⟨k, by rw [hk]⟩
    have inj_iff : Function.Injective (b ∘ i₁.succAbove) ↔ Function.Injective (b ∘ i₂.succAbove) := by
      have himg : Finset.univ.image (b ∘ i₁.succAbove) = Finset.univ.image (b ∘ i₂.succAbove) := by
        ext y; simpa using congrArg (y ∈ ·) hrange
      constructor <;> intro h
      · have hc := (Finset.card_image_of_injective Finset.univ h).symm.trans
          (congrArg Finset.card himg)
        exact fun x y hxy ↦ Finset.card_image_iff.mp hc.symm (Finset.mem_univ x) (Finset.mem_univ y) hxy
      · have hc := (Finset.card_image_of_injective Finset.univ h).symm.trans
          (congrArg Finset.card himg.symm)
        exact fun x y hxy ↦ Finset.card_image_iff.mp hc.symm (Finset.mem_univ x) (Finset.mem_univ y) hxy
    by_cases h₁ : Function.Injective (b ∘ i₁.succAbove)
    · have h₂ : Function.Injective (b ∘ i₂.succAbove) := inj_iff.mp h₁
      rw [dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)]
      have hη : (⟨(b ∘ i₁.succAbove) ∘ Tuple.sort (b ∘ i₁.succAbove),
          Tuple.strictMono_comp_sort h₁⟩ : OrderedTuple N p) =
          ⟨(b ∘ i₂.succAbove) ∘ Tuple.sort (b ∘ i₂.succAbove), Tuple.strictMono_comp_sort h₂⟩ :=
        Subtype.ext (Tuple.comp_sort_eq_comp_sort_of_range_eq h₁ hrange)
      rw [← congrArg (_ • ·) (affineDeRhamPullback_congr_target f U hη
        ((tupleOpen_le_tupleFace V σ i₁).trans
          (tupleOpen_le_preimage_sorted f U V τ hτ (tupleFace σ i₁) h₁))
        ((tupleOpen_le_tupleFace V σ i₂).trans
          (tupleOpen_le_preimage_sorted f U V τ hτ (tupleFace σ i₂) h₂))), ← add_smul]
      have hs₁ := Finset.neg_one_pow_card_univ_inversions_comp_succAbove (R := ℤ) b i₁
      have hs₂ := Finset.neg_one_pow_card_univ_inversions_comp_succAbove (R := ℤ) b i₂
      have hf₁ : Finset.univ.filter (fun j ↦ j < i₁ ∧ b j = b i₁) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hji₁ hbj
        obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hji₁.ne
        obtain ⟨k₂, hk₂⟩ := Fin.exists_succAbove_eq hlt.ne'
        have hkne : k₁ ≠ k₂ := fun h ↦ by
          have := hk₁.symm.trans (congrArg i₁.succAbove h |>.trans hk₂)
          omega
        exact hkne (h₁ (by simp [hk₁, hk₂, hbj, hij]))
      have hf₂ : Finset.univ.filter (fun j ↦ j < i₂ ∧ b j = b i₂) = {i₁} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hji₂, hbj⟩
          by_contra hne
          obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hji₂.ne
          obtain ⟨k₂, hk₂⟩ := Fin.exists_succAbove_eq hlt.ne
          have hkne : k₁ ≠ k₂ := fun h ↦ hne (hk₁.symm.trans (congrArg i₂.succAbove h |>.trans hk₂))
          exact hkne (h₂ (by simp [hk₁, hk₂, hbj, hij]))
        · rintro rfl; exact ⟨hlt, hij⟩
      rw [hf₁, Finset.card_empty, pow_zero, mul_one] at hs₁
      rw [hf₂, Finset.card_singleton, pow_one] at hs₂
      have hcnt : Finset.univ.filter (fun j ↦ b j < b i₂) =
          Finset.univ.filter (fun j ↦ b j < b i₁) := by
        ext j; simp [hij]
      rw [hcnt] at hs₂
      have hcancel :
          (-1 : ℤ) ^ (Finset.univ.filter (fun j ↦ b j < b i₁)).card *
            ((-1 : ℤ) ^ (i₁ : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i₁.succAbove)).card +
              (-1 : ℤ) ^ (i₂ : ℕ) * (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i₂.succAbove)).card) = 0 := by
        calc _ = ((-1 : ℤ) ^ ((Finset.univ.filter fun j ↦ b j < b i₁).card + (i₁ : ℕ)) *
                  (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i₁.succAbove)).card) +
                ((-1 : ℤ) ^ ((Finset.univ.filter fun j ↦ b j < b i₁).card + (i₂ : ℕ)) *
                  (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i₂.succAbove)).card) := by
              rw [pow_add, pow_add]; ring
          _ = (-1 : ℤ) ^ (Finset.univ.inversions b).card +
                (-1 : ℤ) ^ (Finset.univ.inversions b).card * (-1 : ℤ) := by
              rw [← hs₁, ← hs₂]
          _ = 0 := by ring
      have hunit : ((-1 : ℤ) ^ (i₁ : ℕ) *
            (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i₁.succAbove)).card +
          (-1 : ℤ) ^ (i₂ : ℕ) *
            (-1 : ℤ) ^ (Finset.univ.inversions (b ∘ i₂.succAbove)).card) = 0 := by
        have hsq : (-1 : ℤ) ^ (Finset.univ.filter (fun j ↦ b j < b i₁)).card *
            (-1 : ℤ) ^ (Finset.univ.filter (fun j ↦ b j < b i₁)).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc _ = (-1 : ℤ) ^ (Finset.univ.filter fun j ↦ b j < b i₁).card *
                ((-1 : ℤ) ^ (Finset.univ.filter fun j ↦ b j < b i₁).card * _) := by
              rw [← mul_assoc, hsq, one_mul]
          _ = 0 := by rw [hcancel, mul_zero]
      rw [hunit, zero_smul]
    · have h₂ : ¬ Function.Injective (b ∘ i₂.succAbove) := mt inj_iff.mpr h₁
      rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂),
        add_zero]

def cechDeRhamBicomplexPullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) : cechDeRhamBicomplex R Y U ⟶ cechDeRhamBicomplex R X V where
  f p := cechDeRhamColPullback R f U V τ hτ p
  comm' p q h := by
    obtain rfl : q = p + 1 := by simpa using h.symm
    simp only [cechDeRhamBicomplex, CochainComplex.of_d]; exact cechDeRhamColPullback_comm_delta R f U V τ hτ p

def deRhamPullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) (k : ℕ) : DeRhamCohomology R Y U k →ₗ[R] DeRhamCohomology R X V k :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) k).map
    (HomologicalComplex₂.total.map (cechDeRhamBicomplexPullback R f U V τ hτ) (ComplexShape.up ℕ))).hom


end Lib.HilbertModularForms.Geometry.Crystalline
