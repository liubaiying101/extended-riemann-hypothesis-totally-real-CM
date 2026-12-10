module

public import Lib.HilbertGalois.Rational.SigmaAction
import Lib.ClassField.Places.ProfiniteGalois
import Mathlib.Tactic.Lemma

/-!
# The two real infinite places `w₊, w₋` of `realQuadField d`

* Definitions: `realQuadPosPlace d` (`w₊(√d) > 0`) and
  `realQuadNegPlace d = sigmaInfPlace d (realQuadPosPlace d)`.
* Theorems: `realEmb_posPlace_sqrt`, `realEmb_negPlace_sqrt`, `realQuadPosPlace_ne_neg`,
  `realQuad_infinitePlace_univ`, `realEmb_negPlace_eq_posPlace_conj`, `realQuad_norm_eq_mul_embs`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped NumberField

namespace Lib.HilbertGalois.Rational

/-- The infinite place `w₊` of `K_d = ℚ(√d)` sending `√d` to `+√d > 0`. -/
def realQuadPosPlace (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)] :
    InfinitePlace (realQuadField d) :=
  Classical.epsilon fun w : InfinitePlace (realQuadField d) ↦
    0 < realEmb w (realQuadSqrtMem d)

/-- The conjugate infinite place `w₋ = σ(w₊)` of `K_d = ℚ(√d)` sending `√d` to `-√d < 0`. -/
def realQuadNegPlace (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)] :
    InfinitePlace (realQuadField d) :=
  sigmaInfPlace d (realQuadPosPlace d)

private lemma realQuadSqrtMem_sq (d : ℕ) :
    (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) :=
  Subtype.ext (realQuadSqrt_sq d)

private lemma realEmb_sigmaInfPlace {d : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (w : InfinitePlace (realQuadField d)) (x : realQuadField d) :
    realEmb (sigmaInfPlace d w) x = realEmb w (quadGalAut d x) := by
  have hreal : (sigmaInfPlace d w).embedding = w.embedding.comp (quadGalAut d).toRingHom := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (sigmaInfPlace d w)) with h | h
    · exact h
    · have hconj : ComplexEmbedding.conjugate (sigmaInfPlace d w).embedding =
          (sigmaInfPlace d w).embedding :=
        InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal (sigmaInfPlace d w))
      rwa [hconj] at h
  apply Complex.ofReal_injective
  simp [realEmb, InfinitePlace.embedding_of_isReal_apply, hreal]

private lemma realEmb_sqrt_eq_or_neg (d : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (w : InfinitePlace (realQuadField d)) :
    realEmb w (realQuadSqrtMem d) = Real.sqrt d ∨
    realEmb w (realQuadSqrtMem d) = -Real.sqrt d := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, realQuadSqrtMem_sq, map_natCast, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- `realEmb (realQuadPosPlace d) (√d) = +Real.sqrt d` and `realEmb (realQuadNegPlace d) (√d) = -Real.sqrt d`. -/
theorem realEmb_pos_neg_sqrt {d : ℕ} (hd : d.Prime) [NumberField.IsTotallyReal (realQuadField d)] :
    realEmb (realQuadPosPlace d) (realQuadSqrtMem d) = Real.sqrt d ∧
    realEmb (realQuadNegPlace d) (realQuadSqrtMem d) = -Real.sqrt d := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  have hex : ∃ w : InfinitePlace (realQuadField d), 0 < realEmb w (realQuadSqrtMem d) := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace (realQuadField d)))
    rcases realEmb_sqrt_eq_or_neg d w₀ with h | h
    · exact ⟨w₀, h ▸ hsqrt_pos⟩
    · refine ⟨sigmaInfPlace d w₀, ?_⟩
      rw [realEmb_sigmaInfPlace, quadGalAut_sqrt hd, map_neg, h, neg_neg]
      exact hsqrt_pos
  have hpos_gt : 0 < realEmb (realQuadPosPlace d) (realQuadSqrtMem d) :=
    Classical.epsilon_spec hex
  have hpos : realEmb (realQuadPosPlace d) (realQuadSqrtMem d) = Real.sqrt d := by
    rcases realEmb_sqrt_eq_or_neg d (realQuadPosPlace d) with h | h
    · exact h
    · exfalso
      have : (0 : ℝ) < -Real.sqrt d := h ▸ hpos_gt
      linarith [Real.sqrt_nonneg (d : ℝ)]
  refine ⟨hpos, ?_⟩
  rw [realQuadNegPlace, realEmb_sigmaInfPlace, quadGalAut_sqrt hd, map_neg, hpos]

/-- The two real places of `K_d` are distinct and exhaust `Finset.univ`. -/
theorem realQuad_places_univ {d : ℕ} (hd : d.Prime) [NumberField.IsTotallyReal (realQuadField d)] :
    realQuadPosPlace d ≠ realQuadNegPlace d ∧
    (Finset.univ : Finset (InfinitePlace (realQuadField d))) =
      {realQuadPosPlace d, realQuadNegPlace d} := by
  have hne : realQuadPosPlace d ≠ realQuadNegPlace d := by
    intro h
    have hsqrt := congrArg (fun w ↦ realEmb w (realQuadSqrtMem d)) h
    obtain ⟨hp, hn⟩ := realEmb_pos_neg_sqrt hd
    rw [hp, hn] at hsqrt
    have hpos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
    linarith
  refine ⟨hne, ?_⟩
  have hcard : Fintype.card (InfinitePlace (realQuadField d)) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← IsTotallyReal.finrank, finrank_realQuadField_of_prime hd]
  exact (Finset.eq_univ_of_card {realQuadPosPlace d, realQuadNegPlace d}
    (by rw [Finset.card_pair hne, hcard])).symm

/-- `realEmb w₋ x = realEmb w₊ (σ x)` and `realEmb w₊ (σ x) = realEmb w₋ x` for all `x ∈ K_d`. -/
theorem realEmb_negPlace_eq_posPlace_conj {d : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)] (x : realQuadField d) :
    realEmb (realQuadNegPlace d) x = realEmb (realQuadPosPlace d) (quadGalAut d x) := by
  have _ := hd
  exact realEmb_sigmaInfPlace (realQuadPosPlace d) x

/-- The norm `N_{K_d / ℚ}(x)` equals the product of the two real embeddings `w₊(x) · w₋(x)`. -/
theorem realQuad_norm_eq_mul_embs {d : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)] (x : realQuadField d) :
    (Algebra.norm ℚ x : ℝ) =
      realEmb (realQuadPosPlace d) x * realEmb (realQuadNegPlace d) x := by
  have hprod : ∏ w : InfinitePlace (realQuadField d), realEmb w x = (Algebra.norm ℚ x : ℝ) := by
    have h : ((∏ w : InfinitePlace (realQuadField d), realEmb w x : ℝ) : ℂ) =
        ((Algebra.norm ℚ x : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]
      simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x),
        Algebra.norm_eq_prod_embeddings ℚ ℂ x,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom (realQuadField d) ℂ)
          (fun φ : realQuadField d →+* ℂ ↦ φ x)
          (fun σ : realQuadField d →ₐ[ℚ] ℂ ↦ σ x)
          (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      refine Fintype.prod_bijective InfinitePlace.embedding
        ⟨InfinitePlace.embedding_injective _, fun φ ↦
          ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal
            (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        _ _ fun _ ↦ rfl
    exact_mod_cast h
  obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  rw [← hprod, show (∏ w : InfinitePlace (realQuadField d), realEmb w x) =
      ∏ w ∈ (Finset.univ : Finset (InfinitePlace (realQuadField d))), realEmb w x from rfl,
    huniv, Finset.prod_pair hne]

end Lib.HilbertGalois.Rational
