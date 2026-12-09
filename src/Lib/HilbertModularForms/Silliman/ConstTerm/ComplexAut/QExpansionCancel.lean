module

public import Lib.HilbertModularForms.Analytic.QExpansion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Right-Cancellation for `QExpansion.mul` (`QExpansionCancel`)

Proves `QExpansion.mul_right_cancel_of_const_eq_one`: if `hq.const c = 1` for all `c` and
`QExpansion.mul P f₁ hq = QExpansion.mul P f₂ hq`, then `f₁ = f₂`.
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section QExpansionCancel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma prod_realEmb_eq_norm'' (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _ fun _ ↦ rfl
  exact_mod_cast h

private lemma absNorm_idealOfPosElem_lt {P : PolarizationData F} {𝔪 : (Ideal (𝓞 F))⁰}
    {b₁ : F} (hb₁ : b₁ ∈ posSplits P 𝔪) :
    Ideal.absNorm (idealOfPosElem P (posGeneratorClass 𝔪) b₁).1 < Ideal.absNorm 𝔪.1 := by
  let c := posGeneratorClass 𝔪
  let b := posGenerator P 𝔪
  have hb₁_mem := ((finite_pos_split (P.t c) b).mem_toFinset).mp hb₁
  rcases hb₁_mem with ⟨hb₁_t, hb₁_pos, hsub_pos⟩
  have hb₁_ne : b₁ ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hb₁_pos (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this
  have hb_spec := posGenerator_spec P 𝔪
  have hb₁_spec := idealOfPosElem_spec P c hb₁_t hb₁_ne
  let 𝔫₁ := idealOfPosElem P c b₁
  have hlt_real : ∏ w : InfinitePlace F, realEmb w b₁ < ∏ w : InfinitePlace F, realEmb w b := by
    have hlt_w : ∀ w : InfinitePlace F, 0 < realEmb w b₁ ∧ realEmb w b₁ < realEmb w b := fun w ↦
      ⟨by simpa [realEmb] using NumberField.isTotallyPositive_iff.mp hb₁_pos w (IsTotallyReal.isReal w),
       sub_pos.mp <| by
         simpa [realEmb, map_sub] using NumberField.isTotallyPositive_iff.mp hsub_pos w (IsTotallyReal.isReal w)⟩
    have hle_prod (s : Finset (InfinitePlace F)) (hs : s.Nonempty) :
        0 < ∏ w ∈ s, realEmb w b₁ ∧ ∏ w ∈ s, realEmb w b₁ < ∏ w ∈ s, realEmb w b := by
      induction s using Finset.induction with
      | empty => simp at hs
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hlt_w a
        · obtain ⟨ht_pos, ht_lt⟩ := ih ht
          obtain ⟨ha_pos, ha_lt⟩ := hlt_w a
          exact ⟨mul_pos ha_pos ht_pos,
            (mul_lt_mul_of_pos_right ha_lt ht_pos).trans (mul_lt_mul_of_pos_left ht_lt (ha_pos.trans ha_lt))⟩
    exact (hle_prod Finset.univ Finset.univ_nonempty).2
  have hlt_norm : |Algebra.norm ℚ b₁| < |Algebra.norm ℚ b| := by
    have h1 : 0 < Algebra.norm ℚ b₁ := by
      have : (0 : ℝ) < Algebra.norm ℚ b₁ := by
        rw [← prod_realEmb_eq_norm'']
        exact Finset.prod_pos fun w _ ↦
          NumberField.isTotallyPositive_iff.mp hb₁_pos w (IsTotallyReal.isReal w)
      exact_mod_cast this
    have h2 : 0 < Algebra.norm ℚ b := by
      have : (0 : ℝ) < Algebra.norm ℚ b := by
        rw [← prod_realEmb_eq_norm'']
        exact Finset.prod_pos fun w _ ↦
          NumberField.isTotallyPositive_iff.mp hb_spec.1 w (IsTotallyReal.isReal w)
      exact_mod_cast this
    rw [abs_of_pos h1, abs_of_pos h2]
    exact_mod_cast (by simpa [prod_realEmb_eq_norm''] using hlt_real)
  have ht_pos : (0 : ℚ) < FractionalIdeal.absNorm ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (inv_ne_zero (Units.ne_zero (P.t c)))))
  have hN1 : (Ideal.absNorm 𝔫₁.1 : ℚ) =
      |Algebra.norm ℚ b₁| * FractionalIdeal.absNorm ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
    rw [← FractionalIdeal.coeIdeal_absNorm (R := 𝓞 F) (K := F), hb₁_spec, map_mul,
      FractionalIdeal.absNorm_span_singleton]
  have hNm : (Ideal.absNorm 𝔪.1 : ℚ) =
      |Algebra.norm ℚ b| * FractionalIdeal.absNorm ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
    have hmeq : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hb_spec.2, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, mul_one]
    rw [← FractionalIdeal.coeIdeal_absNorm (R := 𝓞 F) (K := F), hmeq, map_mul,
      FractionalIdeal.absNorm_span_singleton]
  exact_mod_cast (show (Ideal.absNorm 𝔫₁.1 : ℚ) < (Ideal.absNorm 𝔪.1 : ℚ) by
    rw [hN1, hNm]; exact mul_lt_mul_of_pos_right hlt_norm ht_pos)

/-- Right-cancellation for `QExpansion.mul` when the right factor has constant terms `1`. -/
theorem QExpansion.mul_right_cancel_of_const_eq_one (P : PolarizationData F) {A : Type*}
    [CommRing A] [IsDomain A] {f₁ f₂ hq : QExpansion F A} (hconst : ∀ c, hq.const c = 1)
    (hmul : QExpansion.mul P f₁ hq = QExpansion.mul P f₂ hq) : f₁ = f₂ := by
  let d : QExpansion F A := f₁ - f₂
  have hd_mul : QExpansion.mul P d hq = 0 := by
    change QExpansion.mul P (f₁ - f₂) hq = 0
    rw [map_sub, LinearMap.sub_apply, hmul, sub_self]
  have hd_const : ∀ c, d.const c = 0 := fun c ↦ by
    have hc := congrFun (congrArg Prod.snd hd_mul) c
    change d.const c * hq.const c = 0 at hc
    simpa [hconst c] using hc
  have hd_coeff : ∀ N : ℕ, ∀ 𝔪 : (Ideal (𝓞 F))⁰, Ideal.absNorm 𝔪.1 = N → d.coeff 𝔪 = 0 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro 𝔪 hN
      have hm := congrFun (congrArg Prod.fst hd_mul) 𝔪
      change d.const (posGeneratorClass 𝔪) * hq.coeff 𝔪 +
          d.coeff 𝔪 * hq.const (posGeneratorClass 𝔪) +
          ∑ b₁ ∈ posSplits P 𝔪,
            d.coeff (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
              hq.coeff (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) = 0 at hm
      rw [hd_const, zero_mul, zero_add, hconst, mul_one] at hm
      have hsum0 : ∑ b₁ ∈ posSplits P 𝔪,
          d.coeff (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
            hq.coeff (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁)) = 0 :=
        Finset.sum_eq_zero fun b₁ hb₁ ↦ by
          rw [ih _ (hN ▸ absNorm_idealOfPosElem_lt hb₁) _ rfl, zero_mul]
      rwa [hsum0, add_zero] at hm
  exact sub_eq_zero.mp <| Prod.ext (funext fun 𝔪 ↦ hd_coeff _ 𝔪 rfl) (funext hd_const)

end QExpansionCancel

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
