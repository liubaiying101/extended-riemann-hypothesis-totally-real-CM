module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Lib.AlgebraicGeometry.AbelianVariety.Cube
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! # The Theorem of the Square and Quadratic Pullbacks

Proves the Theorem of the Square on an abelian variety over an algebraically closed field
(`theorem_of_the_square`, `theorem_of_the_square_leftTranslation`,
`pullback_leftTranslation_inv_mul_invariant`, `pullback_translate_mul_inv`) and the quadratic
pullback law `[n]^* c = c ^ (n ^ 2)` for symmetric line bundle classes (`pullback_mulBy_of_symm`). -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AbelianVariety

private lemma pullback_unit_point_eq_one {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback p.left c = 1 := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) := by
    dsimp [Over.tensorUnit_left]; infer_instance
  exact Subsingleton.elim _ 1

private lemma pullback_toUnit_comp_eq_one {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) {S : Over (Spec (.of K))}
    (p : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (toUnit S ≫ p).left c = 1 := by
  rw [Over.comp_left, ← LineBundleClass.pullback_comp, pullback_unit_point_eq_one,
    LineBundleClass.pullback_one]

private lemma pullback_id_over {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (Over.Hom.left (𝟙 A.toOver)) c = c := by
  rw [Over.id_left, LineBundleClass.pullback_id]

private lemma pullback_one_over {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) {S : Over (Spec (.of K))}
    (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (1 : S ⟶ A.toOver).left c = 1 :=
  pullback_toUnit_comp_eq_one A η[A.toOver] c

/-- **Theorem of the Square** on an abelian variety over an algebraically closed field:
for any two `K`-points `x, y` and line bundle class `c` on `A`,
`t_x^* c · t_y^* c = t_{x * y}^* c · c`. -/
theorem theorem_of_the_square {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (𝟙 A.toOver * (toUnit A.toOver ≫ x)).left c *
      LineBundleClass.pullback (𝟙 A.toOver * (toUnit A.toOver ≫ y)).left c =
      LineBundleClass.pullback (𝟙 A.toOver * (toUnit A.toOver ≫ (x * y))).left c * c := by
  have hpair := pairing_mul_right A (𝟙 A.toOver) (toUnit A.toOver ≫ x) (toUnit A.toOver ≫ y) c
  rw [← MonObj.comp_mul] at hpair
  simp only [LineBundleClass.pairing_def, pullback_id_over, pullback_one_over,
    pullback_toUnit_comp_eq_one, inv_one, mul_one] at hpair
  have hadd := congrArg Additive.ofMul hpair
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at hadd ⊢
  rw [← sub_eq_zero] at hadd ⊢
  rw [← neg_eq_zero, neg_sub]
  rw [← hadd]
  abel

/-- **Theorem of the Square** phrased in terms of `TauCeti.leftTranslation`. -/
theorem theorem_of_the_square_leftTranslation {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (TauCeti.leftTranslation x).hom.left c *
      LineBundleClass.pullback (TauCeti.leftTranslation y).hom.left c =
      LineBundleClass.pullback (TauCeti.leftTranslation (x * y)).hom.left c * c := by
  have hpair := pairing_mul_left A (toUnit A.toOver ≫ x) (toUnit A.toOver ≫ y) (𝟙 A.toOver) c
  rw [← MonObj.comp_mul] at hpair
  simp only [LineBundleClass.pairing_def, pullback_id_over, pullback_one_over,
    pullback_toUnit_comp_eq_one, inv_one, mul_one] at hpair
  simp only [TauCeti.leftTranslation_hom]
  have hadd := congrArg Additive.ofMul hpair
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at hadd ⊢
  rw [← sub_eq_zero] at hadd ⊢
  rw [← neg_eq_zero, neg_sub]
  rw [← hadd]
  abel

/-- Translation invariance of `t_x^* c · c⁻¹`: for any `x, y` and any `c`,
`t_y^* (t_x^* c · c⁻¹) = t_x^* c · c⁻¹`. -/
theorem pullback_leftTranslation_inv_mul_invariant {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x y : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (TauCeti.leftTranslation y).hom.left
      (LineBundleClass.pullback (TauCeti.leftTranslation x).hom.left c * c⁻¹) =
      LineBundleClass.pullback (TauCeti.leftTranslation x).hom.left c * c⁻¹ := by
  have hcomp : (TauCeti.leftTranslation y).hom ≫ (TauCeti.leftTranslation x).hom =
      (TauCeti.leftTranslation (x * y)).hom := by
    rw [TauCeti.comp_leftTranslation_hom, TauCeti.leftTranslation_hom,
      ← _root_.mul_assoc, ← MonObj.comp_mul, TauCeti.leftTranslation_hom]
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp, ← Over.comp_left, hcomp]
  have hsq := congrArg Additive.ofMul (theorem_of_the_square_leftTranslation A x y c)
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at hsq ⊢
  rw [← sub_eq_zero] at hsq ⊢
  rw [← neg_eq_zero, neg_sub]
  rw [← hsq]
  abel

/-- Symmetric-antitranslation corollary of the Theorem of the Square:
for any `x` and any `c`, `t_x^* c · t_{x⁻¹}^* c = c ^ 2`. -/
theorem pullback_translate_mul_inv {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (𝟙 A.toOver * (toUnit A.toOver ≫ x)).left c *
      LineBundleClass.pullback (𝟙 A.toOver * (toUnit A.toOver ≫ x⁻¹)).left c = c ^ 2 := by
  have h := theorem_of_the_square A x x⁻¹ c
  rw [mul_inv_cancel, show (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) = η[A.toOver] from rfl,
    show toUnit A.toOver ≫ η[A.toOver] = (1 : A.toOver ⟶ A.toOver) from rfl,
    _root_.mul_one, pullback_id_over, ← sq] at h
  exact h

private lemma toOverHom_mulBy_zero {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (A.mulBy 0).hom.hom.hom.hom = (1 : A.toOver ⟶ A.toOver) := by
  change AbelianVariety.Hom.toOverHom (A.mulBy 0) = 1
  rw [AbelianVariety.mulBy_zero, AbelianVariety.Hom.toOverHom_one]

private lemma toOverHom_mulBy_one {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (A.mulBy 1).hom.hom.hom.hom = 𝟙 A.toOver := by
  change AbelianVariety.Hom.toOverHom (A.mulBy 1) = 𝟙 A.toOver
  rw [AbelianVariety.mulBy_one, AbelianVariety.Hom.toOverHom_id]

private lemma toOverHom_mulBy_add {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (m n : ℤ) :
    (A.mulBy (m + n)).hom.hom.hom.hom =
      (A.mulBy m).hom.hom.hom.hom * (A.mulBy n).hom.hom.hom.hom := by
  change AbelianVariety.Hom.toOverHom (A.mulBy (m + n)) =
    AbelianVariety.Hom.toOverHom (A.mulBy m) * AbelianVariety.Hom.toOverHom (A.mulBy n)
  rw [AbelianVariety.mulBy_add, AbelianVariety.Hom.toOverHom_mul]

private lemma toOverHom_mulBy_neg {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (n : ℤ) :
    (A.mulBy (-n)).hom.hom.hom.hom = ((A.mulBy n).hom.hom.hom.hom)⁻¹ := by
  change AbelianVariety.Hom.toOverHom (A.mulBy (-n)) =
    (AbelianVariety.Hom.toOverHom (A.mulBy n))⁻¹
  rw [AbelianVariety.mulBy_neg, AbelianVariety.Hom.toOverHom_inv]

private lemma toOverHom_mulBy_sub {K : Type} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (m n : ℤ) :
    (A.mulBy (m - n)).hom.hom.hom.hom =
      (A.mulBy m).hom.hom.hom.hom / (A.mulBy n).hom.hom.hom.hom := by
  change AbelianVariety.Hom.toOverHom (A.mulBy (m - n)) =
    AbelianVariety.Hom.toOverHom (A.mulBy m) / AbelianVariety.Hom.toOverHom (A.mulBy n)
  rw [AbelianVariety.mulBy_sub, AbelianVariety.Hom.toOverHom_div]

/-- Quadratic pullback of a symmetric line bundle class along multiplication by `m : ℕ`. -/
theorem pullback_mulBy_nat_of_symm {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (c : LineBundleClass A.toScheme)
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) (m : ℕ) :
    LineBundleClass.pullback (A.mulBy (m : ℤ)).hom.hom.hom.hom.left c = c ^ (m ^ 2) := by
  have hlaw := parallelogramLaw_of_inv A c hc
  rw [LineBundleClass.parallelogramLaw_iff] at hlaw
  have h1 : LineBundleClass.pullback (A.mulBy 1).hom.hom.hom.hom.left c = c := by
    rw [toOverHom_mulBy_one, pullback_id_over]
  have h0 : LineBundleClass.pullback (A.mulBy 0).hom.hom.hom.hom.left c = 1 := by
    rw [toOverHom_mulBy_zero, pullback_one_over]
  have hstep : ∀ k : ℕ,
      LineBundleClass.pullback (A.mulBy (k : ℤ)).hom.hom.hom.hom.left c = c ^ (k ^ 2) →
      LineBundleClass.pullback (A.mulBy ((k + 1 : ℕ) : ℤ)).hom.hom.hom.hom.left c =
        c ^ ((k + 1) ^ 2) →
      LineBundleClass.pullback (A.mulBy ((k + 2 : ℕ) : ℤ)).hom.hom.hom.hom.left c =
        c ^ ((k + 2) ^ 2) := by
    intro k hk hk1
    have hp := hlaw A.toOver (A.mulBy ((k + 1 : ℕ) : ℤ)).hom.hom.hom.hom (A.mulBy 1).hom.hom.hom.hom
    rw [← toOverHom_mulBy_add A, ← toOverHom_mulBy_sub A] at hp
    have hadd : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hadd, hsub, hk, hk1, h1, pullback_one_over, one_pow, mul_one] at hp
    have hexp : ((k + 1) ^ 2 + 1) * 2 = (k + 2) ^ 2 + k ^ 2 := by ring
    rw [← pow_succ, ← pow_mul, hexp, pow_add] at hp
    exact mul_right_cancel hp
  suffices H : ∀ k : ℕ,
      LineBundleClass.pullback (A.mulBy (k : ℤ)).hom.hom.hom.hom.left c = c ^ (k ^ 2) ∧
      LineBundleClass.pullback (A.mulBy ((k + 1 : ℕ) : ℤ)).hom.hom.hom.hom.left c =
        c ^ ((k + 1) ^ 2) from (H m).1
  intro k
  induction k with
  | zero => exact ⟨by simpa using h0, by simpa using h1⟩
  | succ k ih => exact ⟨ih.2, hstep k ih.1 ih.2⟩

/-- Quadratic pullback of a symmetric line bundle class along multiplication by `n : ℤ`:
`[n]^* c = c ^ (n.natAbs ^ 2)`. -/
theorem pullback_mulBy_of_symm {K : Type} [Field K] [IsAlgClosed K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (c : LineBundleClass A.toScheme)
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) (n : ℤ) :
    LineBundleClass.pullback (A.mulBy n).hom.hom.hom.hom.left c = c ^ (n.natAbs ^ 2) := by
  rcases Int.natAbs_eq n with hn | hn
  · rw [hn]
    exact pullback_mulBy_nat_of_symm A c hc n.natAbs
  · rw [hn, toOverHom_mulBy_neg, Int.natAbs_neg, Int.natAbs_natCast]
    change LineBundleClass.pullback ((A.mulBy (n.natAbs : ℤ)).hom.hom.hom.hom ≫ ι[A.toOver]).left c =
      c ^ (n.natAbs ^ 2)
    rw [Over.comp_left, ← LineBundleClass.pullback_comp, hc]
    exact pullback_mulBy_nat_of_symm A c hc n.natAbs

end Lib.AlgebraicGeometry.AbelianVariety
