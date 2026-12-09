module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamPullbackBicomplex
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary Lemmas for `deRhamPullbackHom` Functoriality

Provides total-complex homotopy (`totalHomotopy`) for bicomplex homotopies and strict composition
functoriality of `cechDeRhamBicomplexPullback` and `deRhamPullback`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section TotalHomotopy

open HomologicalComplex₂ ComplexShape

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C]
  {K L : HomologicalComplex₂ C (up ℕ) (up ℕ)} {f g : K ⟶ L} (h : Homotopy f g)

def totalHom (n m : ℕ) : (K.total (up ℕ)).X n ⟶ (L.total (up ℕ)).X m :=
  K.totalDesc fun p q _ ↦ ε₁ (up ℕ) (up ℕ) (up ℕ) ((up ℕ).prev p, q) •
    ((h.hom p ((up ℕ).prev p)).f q ≫ L.ιTotalOrZero (up ℕ) ((up ℕ).prev p) q m)

@[reassoc]
private lemma ι_totalHom (p p' q n m : ℕ) (hpq : π (up ℕ) (up ℕ) (up ℕ) (p, q) = n)
    (hp : (up ℕ).prev p = p') :
    K.ιTotal (up ℕ) p q n hpq ≫ totalHom h n m =
      ε₁ (up ℕ) (up ℕ) (up ℕ) (p', q) • ((h.hom p p').f q ≫ L.ιTotalOrZero (up ℕ) p' q m) := by
  subst hp; simp [totalHom]

private lemma totalHom_dNext (p q n : ℕ) (hpq : π (up ℕ) (up ℕ) (up ℕ) (p, q) = n) :
    (dNext p h.hom).f q ≫ L.ιTotal (up ℕ) p q n hpq =
      K.d₁ (up ℕ) p q ((up ℕ).next n) ≫ totalHom h ((up ℕ).next n) n := by
  have hp : (up ℕ).Rel p ((up ℕ).next p) := by simp [up_Rel]
  rw [dNext_eq _ hp, HomologicalComplex.comp_f,
    K.d₁_eq (up ℕ) hp q _ (by rw [← hpq, next_π₁ (up ℕ) (up ℕ) hp]),
    Linear.units_smul_comp]
  simp only [Category.assoc]
  rw [ι_totalHom h _ p q _ n _ ((up ℕ).prev_eq' hp)]
  simp [L.ιTotalOrZero_eq (up ℕ) p q n hpq]

private lemma totalHom_prevD (p q n : ℕ) (hpq : π (up ℕ) (up ℕ) (up ℕ) (p, q) = n) :
    (prevD p h.hom).f q ≫ L.ιTotal (up ℕ) p q n hpq =
      K.ιTotal (up ℕ) p q n hpq ≫ totalHom h n ((up ℕ).prev n) ≫ L.D₁ (up ℕ) ((up ℕ).prev n) n := by
  rw [ι_totalHom_assoc h p _ q n _ hpq rfl]
  by_cases hp : (up ℕ).Rel ((up ℕ).prev p) p
  · rw [prevD_eq _ hp, HomologicalComplex.comp_f,
      L.ιTotalOrZero_eq (up ℕ) _ q _ (by rw [← prev_π₁ (up ℕ) (up ℕ) hp, hpq]),
      Linear.units_smul_comp]
    simp only [Category.assoc]
    rw [ι_D₁, L.d₁_eq (up ℕ) hp q n hpq]; simp
  · simp [prevD_eq_zero _ _ hp, h.zero _ _ hp]

private lemma totalHom_vertical (p q n : ℕ) (hpq : π (up ℕ) (up ℕ) (up ℕ) (p, q) = n) :
    K.ιTotal (up ℕ) p q n hpq ≫ totalHom h n ((up ℕ).prev n) ≫ L.D₂ (up ℕ) ((up ℕ).prev n) n =
      -(K.d₂ (up ℕ) p q ((up ℕ).next n) ≫ totalHom h ((up ℕ).next n) n) := by
  rw [ι_totalHom_assoc h p _ q n _ hpq rfl]; have hq : (up ℕ).Rel q ((up ℕ).next q) := by simp [up_Rel]
  by_cases hp : (up ℕ).Rel ((up ℕ).prev p) p
  · have hpq' : π (up ℕ) (up ℕ) (up ℕ) ((up ℕ).prev p, (up ℕ).next q) = n := by
      rw [← hpq, ← next_π₂ (up ℕ) (up ℕ) _ hq, next_π₁ (up ℕ) (up ℕ) hp]
    rw [L.ιTotalOrZero_eq (up ℕ) _ q _ (by rw [← prev_π₁ (up ℕ) (up ℕ) hp, hpq]),
      Linear.units_smul_comp, Category.assoc, ι_D₂, L.d₂_eq (up ℕ) _ hq n hpq',
      K.d₂_eq (up ℕ) p hq _ (by rw [← hpq, next_π₂ (up ℕ) (up ℕ) p hq])]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc]
    rw [ι_totalHom h _ _ ((up ℕ).next q) _ n _ ((up ℕ).prev_eq' hp),
      L.ιTotalOrZero_eq (up ℕ) _ ((up ℕ).next q) n hpq']
    simp only [Linear.comp_units_smul, smul_smul, ε₁_ε₂ (up ℕ) hp hq,
      HomologicalComplex.Hom.comm_assoc, neg_mul, Units.neg_smul]
  · simp only [h.zero _ _ hp, HomologicalComplex.zero_f, zero_comp, smul_zero, zero_eq_neg]
    rw [K.d₂_eq (up ℕ) p hq _ (by rw [← hpq, next_π₂ (up ℕ) (up ℕ) p hq]),
      Linear.units_smul_comp, Category.assoc, ι_totalHom h _ _ _ _ _ _ rfl]; simp [h.zero _ _ hp]

/-- A homotopy between morphisms of `ℕ × ℕ`-bicomplexes induces a homotopy on their total complexes. -/
def totalHomotopy : Homotopy (total.map f (up ℕ)) (total.map g (up ℕ)) where
  hom := totalHom h
  zero n m hnm := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    rw [ι_totalHom h p _ q n m hpq rfl, comp_zero]
    by_cases hp : (up ℕ).Rel ((up ℕ).prev p) p
    · rw [L.ιTotalOrZero_eq_zero, comp_zero, smul_zero]
      intro hm; exact hnm (by simpa only [hpq, hm] using rel_π₁ (up ℕ) (up ℕ) hp q)
    · simp [h.zero _ _ hp]
  comm n := by
    refine total.hom_ext _ fun p q hpq ↦ ?_
    have hn : (up ℕ).Rel n ((up ℕ).next n) := by simp [up_Rel]
    rw [dNext_eq _ hn, Preadditive.comp_add, Preadditive.comp_add]
    have hprev : K.ιTotal (up ℕ) p q n hpq ≫ prevD n (totalHom h) =
        K.ιTotal (up ℕ) p q n hpq ≫ totalHom h n ((up ℕ).prev n) ≫
          (L.total (up ℕ)).d ((up ℕ).prev n) n := by
      by_cases hpn : (up ℕ).Rel ((up ℕ).prev n) n
      · rw [prevD_eq _ hpn]
      · rw [prevD_eq_zero _ _ hpn, comp_zero]
        have hp0 : ¬ (up ℕ).Rel ((up ℕ).prev p) p := fun hp ↦ by
          have h1 : (up ℕ).prev p + 1 = p := by rw [← up_Rel]; exact hp
          have h2 : p + q = n := hpq
          cases n with | zero => omega | succ m => exact hpn (by simp [up_Rel])
        rw [ι_totalHom_assoc h p _ q n _ hpq rfl, h.zero _ _ hp0, HomologicalComplex.zero_f,
          zero_comp, smul_zero, zero_comp]
    rw [hprev, total_d, total_d]
    simp only [Preadditive.add_comp, Preadditive.comp_add, ιTotal_map, ι_D₁_assoc, ι_D₂_assoc]
    rw [congrArg (fun k ↦ k.f q) (h.comm p)]
    simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp]
    rw [totalHom_dNext h p q n hpq, totalHom_prevD h p q n hpq, totalHom_vertical h p q n hpq]
    abel

end TotalHomotopy

private def auxπ (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) {p : ℕ} (σ : OrderedTuple N p) :
    cechDeRhamCol R X U p ⟶ affineDeRhamComplex R X (tupleOpen U σ) := Pi.π _ σ

private lemma auxCol_ext {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N p : ℕ} (U : Fin N → X.Opens) {W : CochainComplex (ModuleCat.{u} R) ℕ}
    {f g : W ⟶ cechDeRhamCol R X U p}
    (h : ∀ σ : OrderedTuple N p, f ≫ auxπ R X U σ = g ≫ auxπ R X U σ) : f = g :=
  Pi.hom_ext _ _ h

private lemma auxColPullback_π (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (τ : Fin M → Fin N)
    (hτ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ j)) (p : ℕ) (σ : OrderedTuple M p) :
    cechDeRhamColPullback R f U V τ hτ p ≫ auxπ R X V σ =
      if h : Function.Injective (τ ∘ σ.1) then
        (-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card •
          (auxπ R Y U ⟨(τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1), Tuple.strictMono_comp_sort h⟩ ≫
            affineDeRhamPullback R f (tupleOpen_le_preimage_sorted f U V τ hτ σ h))
      else 0 := by
  classical exact Pi.lift_comp_π _ _

private lemma sort_comp_comp {N M L p : ℕ} (τ₁ : Fin M → Fin N) (τ₂ : Fin L → Fin M)
    (σ : Fin (p + 1) → Fin L) (hc : Function.Injective ((τ₁ ∘ τ₂) ∘ σ)) :
    let η₂ := (τ₂ ∘ σ) ∘ Tuple.sort (τ₂ ∘ σ)
    ((τ₁ ∘ τ₂) ∘ σ) ∘ Tuple.sort ((τ₁ ∘ τ₂) ∘ σ) = (τ₁ ∘ η₂) ∘ Tuple.sort (τ₁ ∘ η₂) := by
  intro η₂
  refine Tuple.comp_sort_eq_comp_sort_of_range_eq hc ?_
  rw [Function.comp_assoc, Set.range_comp, Set.range_comp τ₁ η₂, Tuple.range_comp_sort]

private lemma sign_comp_comp {N M L p : ℕ} (τ₁ : Fin M → Fin N) (τ₂ : Fin L → Fin M)
    (σ : Fin (p + 1) → Fin L) (hc : Function.Injective ((τ₁ ∘ τ₂) ∘ σ))
    (hb : Function.Injective (τ₂ ∘ σ)) :
    let η₂ := (τ₂ ∘ σ) ∘ Tuple.sort (τ₂ ∘ σ)
    (-1 : ℤ) ^ (Finset.univ.inversions ((τ₁ ∘ τ₂) ∘ σ)).card =
      (-1 : ℤ) ^ (Finset.univ.inversions (τ₁ ∘ η₂)).card *
        (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card := by
  intro η₂
  let s₂ := Tuple.sort (τ₂ ∘ σ)
  have hm : Finset.univ.map s₂.toEmbedding = Finset.univ := Finset.map_univ_equiv s₂
  have hs₂ := Finset.neg_one_pow_card_inversions_comp (R := ℤ) s₂.toEmbedding hb Finset.univ
  have hs₂' : (1 : ℤ) = (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
      (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card := by
    simp only [Equiv.coe_toEmbedding, hm] at hs₂
    rw [Finset.inversions_eq_empty_of_monotone (Tuple.strictMono_comp_sort hb).monotone,
      Finset.card_empty, pow_zero] at hs₂
    exact hs₂
  have hs₁ := Finset.neg_one_pow_card_inversions_comp (R := ℤ) s₂.toEmbedding hc Finset.univ
  simp only [Equiv.coe_toEmbedding, hm] at hs₁
  have hsq : (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card *
      (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsq_s : (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
      (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hinv_s : (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card =
      (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card := by
    calc (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card
        = (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
            ((-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card *
              (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card) := by rw [hsq, mul_one]
      _ = ((-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
            (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card) *
            (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card := by ring
      _ = (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card := by rw [← hs₂', one_mul]
  calc (-1 : ℤ) ^ (Finset.univ.inversions ((τ₁ ∘ τ₂) ∘ σ)).card
      = ((-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
          (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card) *
          (-1 : ℤ) ^ (Finset.univ.inversions ((τ₁ ∘ τ₂) ∘ σ)).card := by rw [hsq_s, one_mul]
    _ = (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
          ((-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
            (-1 : ℤ) ^ (Finset.univ.inversions ((τ₁ ∘ τ₂) ∘ σ)).card) := by ring
    _ = (-1 : ℤ) ^ (Finset.univ.inversions (s₂ : Fin (p + 1) → Fin (p + 1))).card *
          (-1 : ℤ) ^ (Finset.univ.inversions (τ₁ ∘ η₂)).card := by
        rw [← show (((τ₁ ∘ τ₂) ∘ σ) ∘ (s₂ : Fin (p + 1) → Fin (p + 1))) = τ₁ ∘ η₂ from rfl, ← hs₁]
    _ = (-1 : ℤ) ^ (Finset.univ.inversions (τ₁ ∘ η₂)).card *
          (-1 : ℤ) ^ (Finset.univ.inversions (τ₂ ∘ σ)).card := by rw [hinv_s, mul_comm]

lemma cechDeRhamBicomplexPullback_comp (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (g : Y ⟶ Z) [g.IsOver (Spec (.of R))]
    {N M L : ℕ} (U : Fin N → Z.Opens) (V : Fin M → Y.Opens) (W : Fin L → X.Opens)
    (τ₁ : Fin M → Fin N) (τ₂ : Fin L → Fin M) (h₁ : ∀ j, V j ≤ g ⁻¹ᵁ U (τ₁ j))
    (h₂ : ∀ l, W l ≤ f ⁻¹ᵁ V (τ₂ l)) (h₁₂ : ∀ l, W l ≤ (f ≫ g) ⁻¹ᵁ U (τ₁ (τ₂ l))) :
    cechDeRhamBicomplexPullback R (f ≫ g) U W (τ₁ ∘ τ₂) h₁₂ =
      cechDeRhamBicomplexPullback R g U V τ₁ h₁ ≫
        cechDeRhamBicomplexPullback R f V W τ₂ h₂ := by
  classical
  ext p : 1
  refine auxCol_ext W fun σ ↦ ?_
  change cechDeRhamColPullback R (f ≫ g) U W (τ₁ ∘ τ₂) h₁₂ p ≫ auxπ R X W σ =
    (cechDeRhamColPullback R g U V τ₁ h₁ p ≫ cechDeRhamColPullback R f V W τ₂ h₂ p) ≫
      auxπ R X W σ
  rw [auxColPullback_π, Category.assoc, auxColPullback_π]
  by_cases hc : Function.Injective ((τ₁ ∘ τ₂) ∘ σ.1)
  · have hb : Function.Injective (τ₂ ∘ σ.1) := fun i j hij ↦ hc (congrArg τ₁ hij)
    let η₂ : OrderedTuple M p := ⟨(τ₂ ∘ σ.1) ∘ Tuple.sort (τ₂ ∘ σ.1), Tuple.strictMono_comp_sort hb⟩
    have hc₂ : Function.Injective (τ₁ ∘ η₂.1) := fun i j hij ↦ (Tuple.sort (τ₂ ∘ σ.1)).injective (hc hij)
    rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hb),
      Preadditive.comp_zsmul, ← Category.assoc, auxColPullback_π,
      dite_eq_left_of_eq_true (eq_true hc₂), Preadditive.zsmul_comp, smul_smul, Category.assoc]
    have hη : (⟨((τ₁ ∘ τ₂) ∘ σ.1) ∘ Tuple.sort ((τ₁ ∘ τ₂) ∘ σ.1),
          Tuple.strictMono_comp_sort hc⟩ : OrderedTuple N p) =
        ⟨(τ₁ ∘ η₂.1) ∘ Tuple.sort (τ₁ ∘ η₂.1), Tuple.strictMono_comp_sort hc₂⟩ :=
      Subtype.ext (sort_comp_comp τ₁ τ₂ σ.1 hc)
    rw [sign_comp_comp τ₁ τ₂ σ.1 hc hb, mul_comm]
    refine congrArg (_ • ·) ?_
    have hpre : tupleOpen W σ ≤ (f ≫ g) ⁻¹ᵁ
        tupleOpen U ⟨(τ₁ ∘ η₂.1) ∘ Tuple.sort (τ₁ ∘ η₂.1), Tuple.strictMono_comp_sort hc₂⟩ := by
      simpa [Scheme.Hom.comp_base] using (tupleOpen_le_preimage_sorted f V W τ₂ h₂ σ hb).trans
        ((TopologicalSpace.Opens.map f.base).monotone (tupleOpen_le_preimage_sorted g U V τ₁ h₁ η₂ hc₂))
    rw [← affineDeRhamPullback_comp R f g
      (tupleOpen_le_preimage_sorted g U V τ₁ h₁ η₂ hc₂)
      (tupleOpen_le_preimage_sorted f V W τ₂ h₂ σ hb) hpre]
    have hcongr : ∀ {η₁' η₂' : OrderedTuple N p} (hη' : η₁' = η₂')
        {ha : tupleOpen W σ ≤ (f ≫ g) ⁻¹ᵁ tupleOpen U η₁'}
        {hb' : tupleOpen W σ ≤ (f ≫ g) ⁻¹ᵁ tupleOpen U η₂'},
        auxπ R Z U η₁' ≫ affineDeRhamPullback R (f ≫ g) ha =
          auxπ R Z U η₂' ≫ affineDeRhamPullback R (f ≫ g) hb' :=
      fun hη' ↦ by subst hη'; intros; rfl
    exact hcongr hη
  · rw [dite_eq_right_of_eq_false (eq_false hc)]
    by_cases hb : Function.Injective (τ₂ ∘ σ.1)
    · rw [dite_eq_left_of_eq_true (eq_true hb), Preadditive.comp_zsmul, ← Category.assoc,
        auxColPullback_π]
      have hnot : ¬ Function.Injective (τ₁ ∘ (⟨(τ₂ ∘ σ.1) ∘ Tuple.sort (τ₂ ∘ σ.1),
          Tuple.strictMono_comp_sort hb⟩ : OrderedTuple M p).1) := fun h ↦ hc fun i j hij ↦
        (Tuple.sort (τ₂ ∘ σ.1)).symm.injective (h (a₁ := (Tuple.sort (τ₂ ∘ σ.1)).symm i)
          (a₂ := (Tuple.sort (τ₂ ∘ σ.1)).symm j) (by simpa using hij))
      rw [dite_eq_right_of_eq_false (eq_false hnot), zero_comp, smul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hb), comp_zero]

lemma deRhamPullback_comp (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (g : Y ⟶ Z) [g.IsOver (Spec (.of R))]
    {N M L : ℕ} (U : Fin N → Z.Opens) (V : Fin M → Y.Opens) (W : Fin L → X.Opens)
    (τ₁ : Fin M → Fin N) (τ₂ : Fin L → Fin M) (h₁ : ∀ j, V j ≤ g ⁻¹ᵁ U (τ₁ j))
    (h₂ : ∀ l, W l ≤ f ⁻¹ᵁ V (τ₂ l)) (h₁₂ : ∀ l, W l ≤ (f ≫ g) ⁻¹ᵁ U (τ₁ (τ₂ l))) (k : ℕ) :
    deRhamPullback R (f ≫ g) U W (τ₁ ∘ τ₂) h₁₂ k =
      (deRhamPullback R f V W τ₂ h₂ k).comp (deRhamPullback R g U V τ₁ h₁ k) := by
  ext x
  have h := congrArg (fun m ↦ ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
    (ComplexShape.up ℕ) k).map (HomologicalComplex₂.total.map m (ComplexShape.up ℕ))).hom x)
    (cechDeRhamBicomplexPullback_comp R f g U V W τ₁ τ₂ h₁ h₂ h₁₂)
  dsimp only [deRhamPullback]
  rw [HomologicalComplex₂.total.map_comp, Functor.map_comp, ModuleCat.hom_comp] at h; exact h

lemma deRhamPullback_id_comp (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M L : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens) (W : Fin L → X.Opens)
    (τ₁ : Fin M → Fin N) (τ₂ : Fin L → Fin M) (h₁ : ∀ j, V j ≤ f ⁻¹ᵁ U (τ₁ j))
    (h₂ : ∀ l, W l ≤ V (τ₂ l)) (h₁₂ : ∀ l, W l ≤ f ⁻¹ᵁ U (τ₁ (τ₂ l))) (k : ℕ) :
    deRhamPullback R f U W (τ₁ ∘ τ₂) h₁₂ k =
      (deRhamPullback R (𝟙 X) V W τ₂ (by simpa using h₂) k).comp
        (deRhamPullback R f U V τ₁ h₁ k) := by
  have hc : ∀ {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) [f₁.IsOver (Spec (.of R))] [f₂.IsOver (Spec (.of R))]
      (h₁' : ∀ j, W j ≤ f₁ ⁻¹ᵁ U (τ₁ (τ₂ j))) (h₂' : ∀ j, W j ≤ f₂ ⁻¹ᵁ U (τ₁ (τ₂ j))),
      deRhamPullback R f₁ U W (τ₁ ∘ τ₂) h₁' k = deRhamPullback R f₂ U W (τ₁ ∘ τ₂) h₂' k :=
    fun hf ↦ by subst hf; intros; rfl
  exact (hc (Category.id_comp f).symm h₁₂ (fun l ↦ by simpa using h₁₂ l)).trans
    (deRhamPullback_comp R (𝟙 X) f U V W τ₁ τ₂ h₁ (by simpa using h₂) _ k)

end Lib.HilbertModularForms.Geometry.Crystalline
