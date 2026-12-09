module

public import Lib.HilbertGalois.Quaternion.QuadraticCharacters
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinReciprocity
import Lib.HilbertGalois.Quaternion.Existence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Real-place approximation and global Artin reciprocity for split-at-infinity algebras

Weak approximation at infinite places of a totally real number field `F`, yielding sign-prescribed
units and triviality of the global quadratic Artin symbol when `D.ramInfPlaces = ∅`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

lemma approx_realEmb [NumberField.IsTotallyReal F] (target : InfinitePlace F → F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : F, ∀ τ : InfinitePlace F, |realEmb τ x - realEmb τ (target τ)| < δ := by
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (InfinitePlace.denseRange_algebraMap_pi F)
    (fun τ ↦ WithAbs.toAbs τ.val (target τ)) δ hδ
  refine ⟨x, fun τ ↦ ?_⟩
  have hdist := (dist_pi_lt_iff hδ).mp hx τ
  rw [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at hdist
  have hval : τ ((WithAbs.toAbs τ.val (target τ)).ofAbs -
      ((algebraMap F (∀ v : InfinitePlace F, WithAbs v.val) x) τ).ofAbs) =
      |realEmb τ x - realEmb τ (target τ)| := by
    have heq : (WithAbs.toAbs τ.val (target τ)).ofAbs -
        ((algebraMap F (∀ v : InfinitePlace F, WithAbs v.val) x) τ).ofAbs = target τ - x := rfl
    rw [heq, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ), Real.norm_eq_abs,
      map_sub, abs_sub_comm]
    rfl
  exact hval ▸ hdist

lemma exists_totallyPositive_conic_denom [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hinf : D.ramInfPlaces = ∅) :
    ∃ x₀ : F, New.IsTotallyPositive ((1 - D.a * x₀ ^ 2) / D.b) := by
  have hsplit (τ : InfinitePlace F) : 0 < realEmb τ D.a ∨ 0 < realEmb τ D.b := by
    rw [← D.isSplitAtInfPlace_iff τ]
    by_contra h
    have : τ ∈ D.ramInfPlaces := h
    rw [hinf] at this
    exact this
  let target : InfinitePlace F → F := fun τ ↦
    if 0 < realEmb τ D.b then 0 else ((Nat.ceil (1 + (realEmb τ D.a)⁻¹) + 1 : ℕ) : F)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun τ : InfinitePlace F ↦
    if 0 < realEmb τ D.b then (1 + |realEmb τ D.a|)⁻¹ else 1
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun τ _ ↦ by split_ifs <;> positivity
  obtain ⟨x₀, hx₀⟩ := approx_realEmb target hδ_pos
  refine ⟨x₀, fun φ ↦ ?_⟩
  let τ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp φ)
  have hφ_eq : realEmb τ = φ := by
    ext y
    have hre := congrArg Complex.re (RingHom.congr_fun
      (InfinitePlace.embedding_mk_eq_of_isReal (by ext; simp :
        ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ))) y)
    change Complex.re (τ.embedding y) = φ y at hre
    rw [← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) y] at hre
    exact (Complex.ofReal_re _).symm.trans hre
  rw [← hφ_eq, map_div₀, map_sub, map_one, map_mul, map_pow]
  have hτ_lt := (hx₀ τ).trans_le (Finset.inf'_le _ (Finset.mem_univ τ))
  by_cases hb : 0 < realEmb τ D.b
  · simp only [target, hb, ↓reduceIte, map_zero, sub_zero] at hτ_lt
    have hx_sq := pow_lt_pow_left₀ hτ_lt (abs_nonneg _) two_ne_zero
    have h2 : |realEmb τ D.a| * (1 + |realEmb τ D.a|)⁻¹ ^ 2 < 1 := by
      have hpos : 0 < 1 + |realEmb τ D.a| := by positivity
      rw [inv_pow, mul_inv_lt_iff₀ (pow_pos hpos 2)]
      nlinarith [abs_nonneg (realEmb τ D.a)]
    have hax : realEmb τ D.a * realEmb τ x₀ ^ 2 < 1 := by
      calc realEmb τ D.a * realEmb τ x₀ ^ 2 ≤ |realEmb τ D.a| * |realEmb τ x₀| ^ 2 := by
            rw [sq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |realEmb τ D.a| * (1 + |realEmb τ D.a|)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left hx_sq.le (abs_nonneg _)
        _ < 1 := h2
    exact div_pos (sub_pos.mpr hax) hb
  · have hb_lt : realEmb τ D.b < 0 := lt_of_le_of_ne (not_lt.mp hb) ((map_ne_zero _).mpr D.hb)
    have ha_pos : 0 < realEmb τ D.a := (hsplit τ).resolve_right hb
    simp only [target, hb, ↓reduceIte, map_natCast] at hτ_lt
    push_cast at hτ_lt
    have hceil : 1 + (realEmb τ D.a)⁻¹ ≤ (Nat.ceil (1 + (realEmb τ D.a)⁻¹) : ℝ) := Nat.le_ceil _
    have hx_gt : (realEmb τ D.a)⁻¹ + 1 < realEmb τ x₀ := by linarith [(abs_lt.mp hτ_lt).1]
    have hx1 : 1 < realEmb τ x₀ := by linarith [inv_pos.mpr ha_pos]
    have hax1 : 1 < realEmb τ D.a * realEmb τ x₀ := by
      simpa [mul_inv_cancel₀ ha_pos.ne'] using
        mul_lt_mul_of_pos_left (by linarith : (realEmb τ D.a)⁻¹ < realEmb τ x₀) ha_pos
    exact div_pos_of_neg_of_neg (sub_neg.mpr (by nlinarith)) hb_lt

lemma abelianLift_artinMap_quadChar_eq_one_of_ramInfPlaces_empty
    {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [Algebra K New.Ω]
    (D : QuatAlg K) (hinf : D.ramInfPlaces = ∅) :
    New.QZChar.abelianLift (quadChar (Units.mk0 D.a D.ha))
      (New.artinMap Gal(New.Ω/K) (New.principalIdele (Units.mk0 D.b D.hb))) = 1 := by
  let a := Units.mk0 D.a D.ha
  let b := Units.mk0 D.b D.hb
  obtain ⟨x₀, hw₀_pos⟩ := exists_totallyPositive_conic_denom D hinf
  let w₀ : K := (1 - D.a * x₀ ^ 2) / D.b
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have hφ := hw₀_pos (realEmb (Classical.arbitrary _))
    change 0 < realEmb _ w₀ at hφ
    rw [h0, map_zero] at hφ
    exact lt_irrefl 0 hφ
  let y₀ := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω w₀) two_pos).choose
  have hy₀ : y₀ ^ 2 = algebraMap K New.Ω w₀ :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω w₀) two_pos).choose_spec
  let U : OpenSubgroup Gal(New.Ω/K) :=
    ⟨MulAction.stabilizer Gal(New.Ω/K) y₀,
      (inferInstance : New.IsProGalois Gal(New.Ω/K) K New.Ω).isOpen_stabilizer y₀⟩
  have hU : ∀ c : Gal(New.Ω/K), New.IsComplexConj c → c ∈ U := by
    rintro c ⟨j, hj⟩
    let φ : K →+* ℝ := (New.Cohomology.isReal_comp_algebraMap hj).embedding
    have hsq : j y₀ ^ 2 = (φ w₀ : ℂ) := by simpa [φ] using congrArg j hy₀
    have him : (j y₀).im = 0 := by
      have him2 := congrArg Complex.im hsq
      have hre2 := congrArg Complex.re hsq
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at him2 hre2
      rcases mul_eq_zero.mp (by linarith : (j y₀).re * (j y₀).im = 0) with hre0 | him0
      · exfalso; nlinarith [hw₀_pos φ]
      · exact him0
    exact j.injective ((hj y₀).trans (Complex.conj_eq_iff_im.mpr him))
  let H : Subgroup Gal(New.Ω/K) := U.toSubgroup
  have : IsClosed (H : Set Gal(New.Ω/K)) := U.isClosed
  let L := New.fixedFieldOf H
  let χL := New.QZChar.comap (New.subgroupIncl H) (quadChar a)
  let α := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hα : α ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  refine New.artin_reciprocity U hU ?_
  change New.cyclicClass New.unitsRep χL
    (New.DiscreteUnits.ofBase H New.Ω (Additive.ofMul (b.map (algebraMap K L).toMonoidHom))) = 0
  refine (cyclicClass_eq_zero_iff_conic (G := H) (K := L) (E := New.Ω) (χ := χL)
    (a := a.map (algebraMap K L).toMonoidHom) hα (fun u ↦ quadChar_apply_eq_zero_iff a hα u.1)
    (b.map (algebraMap K L).toMonoidHom)).mpr ⟨algebraMap K L x₀, ⟨y₀, fun u ↦ u.property⟩, ?_⟩
  apply Subtype.ext
  change algebraMap K New.Ω D.a * algebraMap K New.Ω x₀ ^ 2 + algebraMap K New.Ω D.b * y₀ ^ 2 = 1
  rw [hy₀, ← map_pow, ← map_mul, ← map_mul, ← map_add]
  have heq : D.a * x₀ ^ 2 + D.b * w₀ = 1 := by dsimp [w₀]; field_simp [D.hb]; ring
  rw [heq, map_one]

lemma exists_unit_sign_iff [NumberField.IsTotallyReal F] (S : Set (InfinitePlace F)) :
    ∃ u : Fˣ, ∀ τ : InfinitePlace F, realEmb τ u < 0 ↔ τ ∈ S := by
  classical
  obtain ⟨x, hx⟩ := approx_realEmb (fun τ ↦ if τ ∈ S then (-1 : F) else 1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have h := hx (Classical.arbitrary _)
    split_ifs at h <;> simp [h0] at h <;> norm_num at h
  refine ⟨Units.mk0 x hx0, fun τ ↦ ?_⟩
  have h := hx τ
  split_ifs at h with hmem <;> simp [hmem] at h ⊢ <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]

end Lib.HilbertGalois
