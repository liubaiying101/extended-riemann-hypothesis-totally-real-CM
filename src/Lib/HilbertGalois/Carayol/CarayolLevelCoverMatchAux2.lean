module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverRing
public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Lib.ClassField.Global.Chebotarev
import Lib.HilbertGalois.Carayol.CarayolKugaSatoCentral
import Lib.HilbertGalois.Carayol.CarayolSplitPrimeGlue
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero

/-!
# Auxiliary Lemmas for Level-Matched `CarayolLevelCoverDatum` (Part 2)

1. `carayolLieDet_notMem_of_splitPos`: proves `carayolLieDet α_lev ∉ w.asIdeal` at every positive-half
   place `w` above `q ∈ Q` outside `W_congr ∪ {w₁, star w₁}`.
2. `exists_aux_w1_and_sibling`: Chebotarev construction of split places `w₁, w₂` above a common prime
   `p₁ ∤ P_avoid` with `w₂.below F ≠ w₁.below F` and `w₂.below ℚ = w₁.below ℚ`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LevelMatchHelpers2

/-- Lie-determinant non-vanishing at any positive-half place `w` above `q ∈ Q` outside
`W_congr ∪ {w₁, star w₁}`. -/
lemma carayolLieDet_notMem_of_splitPos {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {b : ℕ → ℤ} {W_congr : Finset (New.FinPlace (cmCompositum F d))}
    {w₁ : New.FinPlace (cmCompositum F d)}
    {α_lev : 𝓞 (cmCompositum F d)}
    (hα_mem : ∀ w' : New.FinPlace (cmCompositum F d), α_lev ∈ w'.asIdeal ↔ w' ∈ W_congr ∨ w' = w₁ ∨ w' = star w₁)
    (hW_not_neg : ∀ w' ∈ W_congr, w' ∉ carayolSplitNegHalf (F := F) d Q b)
    (hw₁_not_neg : w₁ ∉ carayolSplitNegHalf (F := F) d Q b)
    (hsw₁_not_neg : star w₁ ∉ carayolSplitNegHalf (F := F) d Q b)
    {w : New.FinPlace (cmCompositum F d)} {q : ℕ} (hq : q ∈ Q)
    (hq_w : (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hb_w : carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hw_W : w ∉ W_congr) (hw_w1 : w ≠ w₁) (hw_sw1 : w ≠ star w₁) :
    carayolLieDet (F := F) α_lev ∉ w.asIdeal := by
  let E := cmCompositum F d
  let _ : Algebra (New.QuadField d) E := (quadFieldToCompositum F d).toAlgebra
  refine carayolLieDet_notMem (fun h ↦ by rcases (hα_mem w).mp h with h1 | rfl | rfl <;> contradiction) ?_
  intro w' hw'_bel hmem
  have hq_K : (q : 𝓞 (New.QuadField d)) ∈ (w.below (New.QuadField d)).asIdeal := by
    change algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (q : 𝓞 (New.QuadField d)) ∈ w.asIdeal
    simpa using hq_w
  have hq_w' : (q : 𝓞 E) ∈ w'.asIdeal := by
    have h1 : (q : 𝓞 (New.QuadField d)) ∈ (w'.below (New.QuadField d)).asIdeal := by
      rw [hw'_bel, New.mem_star_place]; simpa using hq_K
    simpa using (Ideal.mem_comap.mp h1)
  let pb := IntermediateField.adjoin.powerBasis (New.QuadField.isIntegral_I_mul_sqrt d)
  let gK : New.QuadField d := pb.gen
  have hpb_sq : gK ^ 2 = -(d : New.QuadField d) := by
    apply Subtype.ext
    change (Complex.I * (Real.sqrt d : ℂ)) ^ 2 = -(d : ℂ)
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; simp
  have hhalf_int : IsIntegral ℤ ((1 + gK) / 2 : New.QuadField d) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (((d + 1) / 4 : ℕ) : ℤ), ?_, ?_⟩
    · have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic :=
        Polynomial.monic_X_pow_sub (by norm_num)
      exact h1.add_of_left (by
        calc (Polynomial.C (((d + 1) / 4 : ℕ) : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
          _ < (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simp)]; simp)
    · have h4 : 4 ∣ d + 1 := by have := Fact.out (p := d % 4 = 3); omega
      have hdiv : (((d + 1) / 4 : ℕ) : New.QuadField d) * 4 = (d : New.QuadField d) + 1 := by
        exact_mod_cast Nat.div_mul_cancel h4
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        eq_intCast, Int.cast_natCast, Polynomial.eval₂_natCast]
      apply mul_right_cancel₀ (show (4 : New.QuadField d) ≠ 0 by norm_num)
      rw [zero_mul]; linear_combination hpb_sq + hdiv
  let halfK : 𝓞 (New.QuadField d) := ⟨(1 + gK) / 2, hhalf_int⟩
  have hgen_map : quadFieldToCompositum F d gK = sqrtNegDGen F d := by
    dsimp only [quadFieldToCompositum, New.QuadField.embOfSqrt, gK]
    exact pb.lift_gen _ _
  have hhalf_map : algebraMap (𝓞 (New.QuadField d)) (𝓞 E) halfK = carayolHalfInt F d := by
    apply Subtype.ext
    change quadFieldToCompositum F d ((1 + gK) / 2) = (1 + sqrtNegDGen F d) / 2
    rw [map_div₀, map_add, map_one, map_ofNat, hgen_map]
  have hpos_K : halfK - (b q : 𝓞 (New.QuadField d)) ∈ (w.below (New.QuadField d)).asIdeal := by
    change algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (halfK - (b q : 𝓞 (New.QuadField d))) ∈ w.asIdeal
    simpa [map_sub, map_intCast, hhalf_map] using hb_w
  have hneg_w' : star (carayolHalfInt F d) - (b q : 𝓞 E) ∈ w'.asIdeal := by
    have h1 : star (halfK - (b q : 𝓞 (New.QuadField d))) ∈ (w'.below (New.QuadField d)).asIdeal := by
      rw [hw'_bel, New.mem_star_place, star_star]; exact hpos_K
    have h2 : algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (star halfK - (b q : 𝓞 (New.QuadField d))) ∈ w'.asIdeal := by
      simpa [map_sub, map_intCast] using Ideal.mem_comap.mp h1
    have hst_half : algebraMap (𝓞 (New.QuadField d)) (𝓞 E) (star halfK) = star (carayolHalfInt F d) := by
      apply Subtype.ext
      change quadFieldToCompositum F d (star halfK.val) = star (carayolHalfInt F d).val
      have hτ : InfinitePlace F := Classical.arbitrary _
      apply (cmEmbAt F d hτ).injective
      have hcomp (x : New.QuadField d) : cmEmbAt F d hτ (quadFieldToCompositum F d x) = ((New.QuadField d).val x : ℂ) := by
        have halg : ((cmEmbAt F d hτ).comp (quadFieldToCompositum F d).toRingHom).toRatAlgHom =
            (New.QuadField d).val := pb.algHom_ext <| by
          change cmEmbAt F d hτ (quadFieldToCompositum F d pb.gen) = Complex.I * (Real.sqrt d : ℂ)
          rw [hgen_map, (cmEmbAt_spec d hτ).2.1]
        exact DFunLike.congr_fun halg x
      rw [(cmEmbAt_spec d hτ).2.2, ← hhalf_map]
      change cmEmbAt F d hτ (quadFieldToCompositum F d (star halfK.val)) =
        starRingEnd ℂ (cmEmbAt F d hτ (quadFieldToCompositum F d halfK.val))
      rw [hcomp, hcomp]
      exact New.QuadField.coe_star_eq_conj d halfK.val
    simpa [map_sub, map_intCast, hst_half] using h2
  have hw'_neg : w' ∈ carayolSplitNegHalf (F := F) d Q b := ⟨q, hq, hq_w', hneg_w'⟩
  rcases (hα_mem w').mp hmem with h1 | rfl | rfl
  · exact hW_not_neg w' h1 hw'_neg
  · exact hw₁_not_neg hw'_neg
  · exact hsw₁_not_neg hw'_neg

/-- Chebotarev existence of split places `w₁, w₂` of `E_d` above a common prime `p₁ ∤ P_avoid` with
`w₂.below F ≠ w₁.below F`, `w₂.below ℚ = w₁.below ℚ`, `star w₁ ≠ w₁`, `star w₂ ≠ w₂`, and
`New.chiK d p₁ = 1`. -/
lemma exists_aux_w1_and_sibling (hF2 : 2 ≤ Module.finrank ℚ F) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {P_avoid : ℕ} (hP : 0 < P_avoid) :
    ∃ (w₁ w₂ : New.FinPlace (cmCompositum F d)) (p₁ : ℕ),
      p₁.Prime ∧ ¬ p₁ ∣ P_avoid ∧
      (p₁ : 𝓞 F) ∈ (w₁.below F).asIdeal ∧ (p₁ : 𝓞 F) ∈ (w₂.below F).asIdeal ∧
      w₁.q = p₁ ∧ (w₁.below F).q = p₁ ∧
      star w₁ ≠ w₁ ∧ star w₂ ≠ w₂ ∧
      w₂.below F ≠ w₁.below F ∧ w₂.below ℚ = w₁.below ℚ ∧
      New.chiK d p₁ = 1 := by
  classical
  let E := cmCompositum F d
  have : NeZero P_avoid := ⟨hP.ne'⟩
  have : NeZero d := ⟨(Fact.out : Nat.Prime d).ne_zero⟩
  have : NeZero (2 : ℕ) := ⟨by norm_num⟩
  have h_above (S : Set (New.FinPlace F)) (hS : S.Finite) :
      (New.FinPlace.below F ⁻¹' S : Set (New.FinPlace E)).Finite := by
    simpa [Set.preimage_compl] using New.tendsto_place_comap_cofinite (algebraMap F E) hS.compl_mem_cofinite
  have hdiff_fin : {v : New.FinPlace F | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
    Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  let S_E : Set (New.FinPlace E) :=
    (New.FinPlace.below F ⁻¹' {v : New.FinPlace F | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}) ∪
      {w : New.FinPlace E | (P_avoid : 𝓞 E) ∈ w.asIdeal} ∪
      {w : New.FinPlace E | (d : 𝓞 E) ∈ w.asIdeal} ∪
      {w : New.FinPlace E | ((2 : ℕ) : 𝓞 E) ∈ w.asIdeal}
  have hSE_fin : S_E.Finite :=
    (((h_above _ hdiff_fin).union (New.finite_natCast_mem (K := E) P_avoid)).union
      (New.finite_natCast_mem (K := E) d)).union (New.finite_natCast_mem (K := E) 2)
  obtain ⟨w₁, hw₁_not, hp₁_prime, -⟩ :=
    New.chebotarev (K := E) isOpen_univ Set.univ_nonempty hSE_fin
  let p₁ := w₁.q
  have hp₁_memE : (p₁ : 𝓞 E) ∈ w₁.asIdeal := Ideal.absNorm_mem w₁.asIdeal
  have hp₁_memF : (p₁ : 𝓞 F) ∈ (w₁.below F).asIdeal := by simpa using hp₁_memE
  have hq₁_F : (w₁.below F).q = p₁ :=
    (hp₁_prime.pow_eq_iff.mp ((w₁.below F).asIdeal.absNorm_pow_inertiaDeg w₁.asIdeal)).1
  have hp₁_ndvd_P : ¬ p₁ ∣ P_avoid := fun ⟨k, hk⟩ ↦ hw₁_not <| Or.inl <| Or.inl <| Or.inr <| by
    show (P_avoid : 𝓞 E) ∈ w₁.asIdeal; rw [hk, Nat.cast_mul]; exact w₁.asIdeal.mul_mem_right _ hp₁_memE
  have hd_not : (d : 𝓞 F) ∉ (w₁.below F).asIdeal := fun h ↦ hw₁_not <| Or.inl <| Or.inr (by simpa using h)
  have hchi : New.chiK d p₁ = 1 := carayol_chiK_eq_one_of_q_eq_prime hp₁_prime rfl hd_not
  have hndiff : ¬ (w₁.below F).asIdeal ∣ differentIdeal ℤ (𝓞 F) := fun h ↦ hw₁_not (Or.inl (Or.inl (Or.inl h)))
  have hnsq : (p₁ : 𝓞 F) ∉ (w₁.below F).asIdeal ^ 2 := fun hsq ↦ hndiff <| by
    have : (Ideal.span {(p₁ : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp₁_prime).irreducible
    simpa using pow_sub_one_dvd_differentIdeal ℤ (w₁.below F).asIdeal 2
      (show (Ideal.span {(p₁ : ℤ)}) ≠ ⊥ from by simp; exact hp₁_prime.ne_zero)
      (by simp [Ideal.map_span, hsq] :
        (w₁.below F).asIdeal ^ 2 ∣ (Ideal.span {(p₁ : ℤ)}).map (algebraMap ℤ (𝓞 F)))
  have hsib : HasSiblingPlace (w₁.below F) :=
    hasSiblingPlace_of_prime_q_unramified hF2 (hq₁_F ▸ hp₁_prime) (hq₁_F ▸ hnsq)
  obtain ⟨v₂, hv₂_ne, hv₂_mem⟩ := hsib
  have hp₁_v₂ : (p₁ : 𝓞 F) ∈ v₂.asIdeal := by
    rw [hq₁_F, hp₁_prime.minFac_eq] at hv₂_mem; exact hv₂_mem
  have hstar_of_mem {v : New.FinPlace F} (hv : (p₁ : 𝓞 F) ∈ v.asIdeal) :
      ∃ w : New.FinPlace E, w.below F = v ∧ star w ≠ w := by
    have h1 : ∃ w : New.FinPlace E, w.below F = v := by
      let _ : Algebra.IsIntegral (𝓞 F) (𝓞 E) := .of_finite (𝓞 F) (𝓞 E)
      have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 E)) := fun x y hxy ↦
        Subtype.ext ((algebraMap F E).injective (congrArg Subtype.val hxy))
      have hker : RingHom.ker (algebraMap (𝓞 F) (𝓞 E)) ≤ v.asIdeal := by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le
      obtain ⟨P, hP_prime, hP_under⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain v.asIdeal hker
      have hP_ne : P ≠ ⊥ := fun h0 ↦ v.ne_bot <| by
        have h1 := hP_under; rw [h0, Ideal.under_bot] at h1; exact h1.symm
      exact ⟨⟨P, hP_prime, hP_ne⟩, IsDedekindDomain.HeightOneSpectrum.ext hP_under⟩
    obtain ⟨w, rfl⟩ := h1
    have hp₁_w : (p₁ : 𝓞 E) ∈ w.asIdeal := by simpa [New.FinPlace.mem_comap] using hv
    obtain ⟨b₀, -, hcop₀, hmem₀⟩ := exists_carayol_split_root_at_place (F := F) (d := d) hp₁_prime hchi hp₁_w
    have hst : star w ≠ w := fun heq ↦ by
      have hneg : star (carayolHalfInt F d) - (b₀ : 𝓞 E) ∈ w.asIdeal := by
        rw [← heq, New.mem_star_place]; simpa [map_sub, map_intCast] using hmem₀
      obtain ⟨x, y, hxy⟩ := hcop₀
      exact (w.asIdeal.eq_top_iff_one.not.mp w.isPrime.ne_top)
        (hxy ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left x hmem₀) (w.asIdeal.mul_mem_left y hneg))
    exact ⟨w, rfl, hst⟩
  have hstar_w₁ : star w₁ ≠ w₁ := by
    obtain ⟨b₀, -, hcop₀, hmem₀⟩ := exists_carayol_split_root_at_place (F := F) (d := d) hp₁_prime hchi hp₁_memE
    intro heq
    have hneg : star (carayolHalfInt F d) - (b₀ : 𝓞 E) ∈ w₁.asIdeal := by
      rw [← heq, New.mem_star_place]; simpa [map_sub, map_intCast] using hmem₀
    obtain ⟨x, y, hxy⟩ := hcop₀
    exact (w₁.asIdeal.eq_top_iff_one.not.mp w₁.isPrime.ne_top)
      (hxy ▸ w₁.asIdeal.add_mem (w₁.asIdeal.mul_mem_left x hmem₀) (w₁.asIdeal.mul_mem_left y hneg))
  obtain ⟨w₂, hw₂_bel, hstar_w₂⟩ := hstar_of_mem hp₁_v₂
  have hw₂_Q : w₂.below ℚ = w₁.below ℚ := by
    have h_span_eq (u : New.FinPlace ℚ) (hp : (p₁ : 𝓞 ℚ) ∈ u.asIdeal) :
        u.asIdeal = Ideal.span {(p₁ : 𝓞 ℚ)} := by
      have hmap : Ideal.map Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p₁ : 𝓞 ℚ)}) =
          Ideal.span {(p₁ : ℤ)} := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have hpre : Ideal.comap Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p₁ : ℤ)}) =
          Ideal.span {(p₁ : 𝓞 ℚ)} := by
        rw [← hmap, Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom Rat.ringOfIntegersEquiv.bijective]
      have hmax : (Ideal.span {(p₁ : 𝓞 ℚ)}).IsMaximal := by
        have hmaxZ : (Ideal.span {(p₁ : ℤ)}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp₁_prime).irreducible
        exact hpre ▸ Ideal.comap_isMaximal_of_surjective Rat.ringOfIntegersEquiv.toRingHom
          Rat.ringOfIntegersEquiv.surjective (K := Ideal.span {(p₁ : ℤ)})
      exact (hmax.eq_of_le u.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp))).symm
    have hp₁_w2E : (p₁ : 𝓞 E) ∈ w₂.asIdeal := by
      have : (p₁ : 𝓞 F) ∈ (w₂.below F).asIdeal := hw₂_bel ▸ hp₁_v₂
      simpa [New.FinPlace.mem_comap] using this
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [h_span_eq (w₂.below ℚ) (by simpa [New.FinPlace.mem_comap] using hp₁_w2E),
      h_span_eq (w₁.below ℚ) (by simpa [New.FinPlace.mem_comap] using hp₁_memE)]
  exact ⟨w₁, w₂, p₁, hp₁_prime, hp₁_ndvd_P, hp₁_memF, hw₂_bel ▸ hp₁_v₂, rfl, hq₁_F,
    hstar_w₁, hstar_w₂, hw₂_bel ▸ hv₂_ne, hw₂_Q, hchi⟩

end LevelMatchHelpers2

end Lib.HilbertGalois.Carayol
