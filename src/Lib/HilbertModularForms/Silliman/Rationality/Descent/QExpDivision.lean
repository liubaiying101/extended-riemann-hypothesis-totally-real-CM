module

public import Lib.HilbertModularForms.Analytic.QExpansion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Formal `QExpansion` Powers and Exact Division by `const = 1` Series (`QExpDivision`)

1. `qExpPowPos`: positive powers under `QExpansion.mul P` and base-change compatibility.
2. `idealOfPosElem_posGenerator`, `idealOfPosElem_unit_mul`, `posGeneratorClass_idealOfPosElem`,
   and `absNorm_idealOfPosElem_lt`: strict norm descent on `posSplits P 𝔪`.
3. `qExp_mul_right_cancel_const_one`, `exists_qExp_div_const_one`, and
   `exists_qExp_descent_of_mul_const_one`: unique exact division by any formal `q`-expansion with
   constant term `1` at every cusp over any commutative ring `A`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section QExpPowAndDiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `(n + 1)`-th power in `QExpansion F A` under `QExpansion.mul P`. -/
def qExpPowPos (P : PolarizationData F) {A : Type*} [CommRing A] (q : QExpansion F A) :
    ℕ → QExpansion F A
  | 0 => q
  | n + 1 => QExpansion.mul P q (qExpPowPos P q n)

lemma QExpansion.map_powPos (P : PolarizationData F) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (q : QExpansion F A) (n : ℕ) :
    QExpansion.map φ (qExpPowPos P q n) = qExpPowPos P (QExpansion.map φ q) n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [qExpPowPos]; rw [QExpansion.map_mul, ih]

lemma posGenerator_mem_t (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    posGenerator P 𝔪 ∈ (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) :=
  FractionalIdeal.spanSingleton_le_iff_mem.mp <| by
    rw [(posGenerator_spec P 𝔪).2]
    simpa using mul_le_mul_of_nonneg_right
      (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦
        FractionalIdeal.coeIdeal_le_one hx) zero_le

lemma ne_zero_of_isTotallyPositive' {x : F} (hx : NumberField.IsTotallyPositive x) : x ≠ 0 :=
  fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hx (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this

lemma idealOfPosElem_posGenerator (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪) = 𝔪 := by
  have hb0 := ne_zero_of_isTotallyPositive' (posGenerator_spec P 𝔪).1
  have hsp := idealOfPosElem_spec P (posGeneratorClass 𝔪) (posGenerator_mem_t P 𝔪) hb0
  rw [(posGenerator_spec P 𝔪).2, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, mul_one] at hsp
  exact Subtype.ext (FractionalIdeal.coeIdeal_injective (R := 𝓞 F) (K := F) hsp)

lemma idealOfPosElem_unit_mul (P : PolarizationData F) (cl : NarrowClassGroup F)
    {b : F} (hb : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) (hb0 : b ≠ 0) (u : (𝓞 F)ˣ) :
    idealOfPosElem P cl (((u : 𝓞 F) : F) * b) = idealOfPosElem P cl b := by
  have hu0 : ((u : 𝓞 F) : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero u)
  have hub : ((u : 𝓞 F) : F) * b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (u : 𝓞 F) hb
  have h1 := idealOfPosElem_spec P cl hub (mul_ne_zero hu0 hb0)
  have h2 := idealOfPosElem_spec P cl hb hb0
  have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((u : 𝓞 F) : F) * b) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ b :=
    FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨u⁻¹, by
      change ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) • (((u : 𝓞 F) : F) * b) = b
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]⟩
  rw [hsp, ← h2] at h1
  exact Subtype.ext (FractionalIdeal.coeIdeal_injective (R := 𝓞 F) (K := F) h1)

lemma posGeneratorClass_idealOfPosElem (P : PolarizationData F) (cl : NarrowClassGroup F)
    {b : F} (hb : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) (hbpos : NumberField.IsTotallyPositive b) :
    posGeneratorClass (idealOfPosElem P cl b) = cl := by
  have hb0 := ne_zero_of_isTotallyPositive' hbpos
  have hspec := idealOfPosElem_spec P cl hb hb0
  have hmk : NarrowClassGroup.mk0 (idealOfPosElem P cl b) = cl⁻¹ := by
    rw [← NarrowClassGroup.mk_mk0]
    have hunit : FractionalIdeal.mk0 F (idealOfPosElem P cl b) =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * (P.t cl)⁻¹ :=
      Units.ext (by simpa [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal] using hspec)
    rw [hunit, map_mul, map_inv, P.mk_t, ← NarrowClassGroup.mkPrincipal_apply,
      NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hbpos, one_mul]
  simp [posGeneratorClass, hmk]

private lemma norm_eq_prod_realEmb (x : F) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ w : InfinitePlace F, realEmb w x := by
  have h : ((Algebra.norm ℚ x : ℚ) : ℂ) = ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact (Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      (fun w : InfinitePlace F ↦ w.embedding x) (fun φ : F →+* ℂ ↦ φ x) fun _ ↦ rfl).symm
  exact_mod_cast h

lemma absNorm_idealOfPosElem_lt (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    {b₁ : F} (hb₁ : b₁ ∈ posSplits P 𝔪) :
    Ideal.absNorm (idealOfPosElem P (posGeneratorClass 𝔪) b₁).1 < Ideal.absNorm 𝔪.1 := by
  set c := posGeneratorClass 𝔪
  set b := posGenerator P 𝔪
  have hb₁' := (Set.Finite.mem_toFinset _).mp hb₁
  have hb₁0 := ne_zero_of_isTotallyPositive' hb₁'.2.1
  have hb0 := ne_zero_of_isTotallyPositive' (posGenerator_spec P 𝔪).1
  have h1 := congrArg FractionalIdeal.absNorm (idealOfPosElem_spec P c hb₁'.1 hb₁0)
  have h2 := congrArg FractionalIdeal.absNorm (posGenerator_spec P 𝔪).2
  rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at h1
  rw [FractionalIdeal.absNorm_span_singleton, map_mul, FractionalIdeal.coeIdeal_absNorm] at h2
  have hNpos : (0 : ℚ) < FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t c))))
  have hprod_lt : ∏ w : InfinitePlace F, realEmb w b₁ < ∏ w : InfinitePlace F, realEmb w b := by
    have hpos (w : InfinitePlace F) : 0 < realEmb w b₁ :=
      NumberField.isTotallyPositive_iff.mp hb₁'.2.1 w (IsTotallyReal.isReal w)
    have hlt (w : InfinitePlace F) : realEmb w b₁ < realEmb w b := by
      have hsub := NumberField.isTotallyPositive_iff.mp hb₁'.2.2 w (IsTotallyReal.isReal w)
      rw [map_sub, sub_pos] at hsub; exact hsub
    let w₀ : InfinitePlace F := Classical.arbitrary _
    rw [← Finset.mul_prod_erase Finset.univ (fun w ↦ realEmb w b₁) (Finset.mem_univ w₀),
      ← Finset.mul_prod_erase Finset.univ (fun w ↦ realEmb w b) (Finset.mem_univ w₀)]
    have hle_prod : ∀ s : Finset (InfinitePlace F),
        ∏ w ∈ s, realEmb w b₁ ≤ ∏ w ∈ s, realEmb w b := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hlt a).le ih (Finset.prod_nonneg fun w _ ↦ (hpos w).le)
          ((hpos a).trans (hlt a)).le
    exact (mul_lt_mul_of_pos_right (hlt w₀) (Finset.prod_pos fun w _ ↦ hpos w)).trans_le
      (mul_le_mul_of_nonneg_left (hle_prod _) ((hpos w₀).trans (hlt w₀)).le)
  have hnorm_lt : Algebra.norm ℚ b₁ < Algebra.norm ℚ b := by
    have hR : ((Algebra.norm ℚ b₁ : ℚ) : ℝ) < ((Algebra.norm ℚ b : ℚ) : ℝ) := by
      rw [norm_eq_prod_realEmb, norm_eq_prod_realEmb]; exact hprod_lt
    exact_mod_cast hR
  have hpos1 : 0 < Algebra.norm ℚ b₁ := NumberField.norm_pos_of_isTotallyPositive hb₁0 hb₁'.2.1
  have hposb : 0 < Algebra.norm ℚ b :=
    NumberField.norm_pos_of_isTotallyPositive hb0 (posGenerator_spec P 𝔪).1
  have hQlt : (Ideal.absNorm (idealOfPosElem P c b₁).1 : ℚ) < (Ideal.absNorm 𝔪.1 : ℚ) := by
    have hinv : FractionalIdeal.absNorm ((P.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
        (FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        map_one]
    rw [h1, hinv, abs_of_pos hpos1]
    have h2' : (Ideal.absNorm 𝔪.1 : ℚ) =
        Algebra.norm ℚ b * (FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
      rw [abs_of_pos hposb] at h2
      field_simp [hNpos.ne'] at h2 ⊢; linarith
    rw [h2']; exact mul_lt_mul_of_pos_right hnorm_lt (inv_pos.mpr hNpos)
  exact_mod_cast hQlt

/-- Uniqueness of division by a formal `q`-expansion with constant term `1` at every cusp. -/
theorem qExp_mul_right_cancel_const_one (P : PolarizationData F) {A : Type*} [CommRing A]
    {f₁ f₂ qH : QExpansion F A} (hH : qH.2 = fun _ ↦ 1)
    (heq : QExpansion.mul P f₁ qH = QExpansion.mul P f₂ qH) : f₁ = f₂ := by
  have h2 : f₁.2 = f₂.2 := funext fun cl ↦ by
    have hc := congrFun (congrArg Prod.snd heq) cl
    change f₁.2 cl * qH.2 cl = f₂.2 cl * qH.2 cl at hc
    simpa [hH] using hc
  have h1 : ∀ n : ℕ, ∀ 𝔪 : (Ideal (𝓞 F))⁰, Ideal.absNorm 𝔪.1 = n → f₁.1 𝔪 = f₂.1 𝔪 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro 𝔪 h𝔪
      have hm := congrFun (congrArg Prod.fst heq) 𝔪
      change f₁.2 (posGeneratorClass 𝔪) * qH.1 𝔪 + f₁.1 𝔪 * qH.2 (posGeneratorClass 𝔪) +
          ∑ b₁ ∈ posSplits P 𝔪, f₁.1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
            qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) =
        f₂.2 (posGeneratorClass 𝔪) * qH.1 𝔪 + f₂.1 𝔪 * qH.2 (posGeneratorClass 𝔪) +
          ∑ b₁ ∈ posSplits P 𝔪, f₂.1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
            qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) at hm
      have hsum : ∑ b₁ ∈ posSplits P 𝔪, f₁.1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
            qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) =
          ∑ b₁ ∈ posSplits P 𝔪, f₂.1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
            qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) :=
        Finset.sum_congr rfl fun b₁ hb₁ ↦ by
          rw [ih _ (h𝔪 ▸ absNorm_idealOfPosElem_lt P 𝔪 hb₁) _ rfl]
      rw [h2, hH, mul_one, mul_one, hsum] at hm
      exact add_left_cancel (add_right_cancel hm)
  exact Prod.ext (funext fun 𝔪 ↦ h1 _ 𝔪 rfl) h2

/-- Existence and uniqueness of `q_f` solving `QExpansion.mul P q_f q_H = q_G` whenever `q_H.2 = 1`. -/
theorem exists_qExp_div_const_one (P : PolarizationData F) {A : Type*} [CommRing A]
    (qH qG : QExpansion F A) (hH : qH.2 = fun _ ↦ 1) :
    ∃! qf : QExpansion F A, QExpansion.mul P qf qH = qG := by
  let wf : WellFounded (InvImage (· < ·) (fun 𝔪 : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm 𝔪.1)) :=
    InvImage.wf _ wellFounded_lt
  let f1 : (Ideal (𝓞 F))⁰ → A := wf.fix fun 𝔪 rec ↦
    qG.1 𝔪 - qG.2 (posGeneratorClass 𝔪) * qH.1 𝔪 -
      ∑ b₁ ∈ (posSplits P 𝔪).attach,
        rec (idealOfPosElem P (posGeneratorClass 𝔪) b₁.1) (absNorm_idealOfPosElem_lt P 𝔪 b₁.2) *
          qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁.1))
  let qf : QExpansion F A := (f1, qG.2)
  have hmul : QExpansion.mul P qf qH = qG := by
    refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_)
    · change qG.2 (posGeneratorClass 𝔪) * qH.1 𝔪 + f1 𝔪 * qH.2 (posGeneratorClass 𝔪) +
        ∑ b₁ ∈ posSplits P 𝔪, f1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
          qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) = qG.1 𝔪
      have hfix : f1 𝔪 = qG.1 𝔪 - qG.2 (posGeneratorClass 𝔪) * qH.1 𝔪 -
          ∑ b₁ ∈ (posSplits P 𝔪).attach,
            f1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁.1) *
              qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁.1)) :=
        WellFounded.fix_eq wf _ 𝔪
      rw [hfix, hH, mul_one, Finset.sum_attach (posSplits P 𝔪)
        (fun b₁ ↦ f1 (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
          qH.1 (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)))]
      ring
    · change qG.2 cl * qH.2 cl = qG.2 cl; rw [hH, mul_one]
  exact ⟨qf, hmul, fun qf' h' ↦ qExp_mul_right_cancel_const_one P hH (h'.trans hmul.symm)⟩

/-- Base-change descent of a quotient by a `const = 1` formal `q`-expansion. -/
theorem exists_qExp_descent_of_mul_const_one (P : PolarizationData F) {A B : Type*}
    [CommRing A] [CommRing B] (φ : A →+* B) {qH qG : QExpansion F A} (hH : qH.2 = fun _ ↦ 1)
    {qfB : QExpansion F B} (hmul : QExpansion.mul P qfB (QExpansion.map φ qH) = QExpansion.map φ qG) :
    ∃ qfA : QExpansion F A, QExpansion.map φ qfA = qfB ∧ QExpansion.mul P qfA qH = qG := by
  obtain ⟨qfA, hqfA, -⟩ := exists_qExp_div_const_one P qH qG hH
  have hH_B : (QExpansion.map φ qH).2 = fun _ ↦ 1 := funext fun cl ↦ by
    change φ (qH.2 cl) = 1; rw [hH, map_one]
  have hmap : QExpansion.mul P (QExpansion.map φ qfA) (QExpansion.map φ qH) = QExpansion.map φ qG := by
    rw [← QExpansion.map_mul, hqfA]
  exact ⟨qfA, qExp_mul_right_cancel_const_one P hH_B (hmap.trans hmul.symm), hqfA⟩

end QExpPowAndDiv

end Lib.HilbertModularForms.Silliman.Rationality.Descent
