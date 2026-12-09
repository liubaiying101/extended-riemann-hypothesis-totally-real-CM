module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Holomorphy of the Fourier-series component `heckeEisComp`

Proves `heckeEisComp_isHolomorphic` by bounding `eisNonconst` polynomially in `N(b)` and
applying the Weierstrass M-test (`LocallyUniformLimit`) on compact subsets of `halfSpaceSet F`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem norm_charOnIdeal_le_one {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔞 : Ideal (𝓞 F)) :
    ‖charOnIdeal ψ 𝔞‖ ≤ 1 := by
  classical
  unfold charOnIdeal
  split_ifs with h
  · have hord : IsOfFinOrder (ψ (idealClass (narrowRayModulus 𝔫) ⟨𝔞, h⟩)) :=
      MonoidHom.isOfFinOrder ψ (isOfFinOrder_of_finite _)
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
    have hnorm : ‖((ψ (idealClass (narrowRayModulus 𝔫) ⟨𝔞, h⟩) : ℂˣ) : ℂ)‖ ^ n = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp hnorm |>.le
  · simp

omit [NumberField.IsTotallyReal F] in
private theorem isCoprime_of_isPrime_not_dvd {𝔮 𝔞 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hnd : ¬ 𝔮.1 ∣ 𝔞.1) : IsCoprime 𝔮.1 𝔞.1 :=
  Ideal.isCoprime_iff_sup_eq.mpr <| by_contra fun h ↦ hnd <| Ideal.dvd_iff_le.mpr <| le_sup_right.trans
    ((h𝔮.isMaximal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)).eq_of_le
      h le_sup_left).symm.le

omit [NumberField.IsTotallyReal F] in
private theorem exists_prime_pow_mul_not_dvd {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ (e : ℕ) (𝔞 : (Ideal (𝓞 F))⁰), 𝔪 = 𝔮 ^ e * 𝔞 ∧ ¬ 𝔮.1 ∣ 𝔞.1 := by
  induction hn : Ideal.absNorm 𝔪.1 using Nat.strong_induction_on generalizing 𝔪 with
  | ind n ih =>
    by_cases hdiv : 𝔮.1 ∣ 𝔪.1
    · have hlt : Ideal.absNorm (idealDiv 𝔪 𝔮).1 < Ideal.absNorm 𝔪.1 := by
        have hspec := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) (idealDiv_spec hdiv)
        simp only [Submonoid.coe_mul, map_mul] at hspec
        have := Ideal.absNorm_eq_zero_iff.not.mpr
          (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
        have := Ideal.absNorm_eq_one_iff.not.mpr h𝔮.ne_top
        have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
          (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (idealDiv 𝔪 𝔮).2))
        nlinarith [show 2 ≤ Ideal.absNorm 𝔮.1 by omega]
      obtain ⟨e, 𝔞, h𝔞, hnd⟩ := ih _ (hn ▸ hlt) (idealDiv 𝔪 𝔮) rfl
      exact ⟨e + 1, 𝔞, by rw [idealDiv_spec hdiv, h𝔞, pow_succ', mul_assoc], hnd⟩
    · exact ⟨0, 𝔪, by simp, hdiv⟩

omit [NumberField.IsTotallyReal F] in
private theorem card_idealDivisors_le_absNorm (𝔪 : (Ideal (𝓞 F))⁰) :
    (idealDivisors 𝔪).card ≤ Ideal.absNorm 𝔪.1 := by
  induction hn : Ideal.absNorm 𝔪.1 using Nat.strong_induction_on generalizing 𝔪 with
  | ind n ih =>
    by_cases htop : 𝔪.1 = ⊤
    · have hm1 : 𝔪 = 1 := Subtype.ext (by simpa using htop)
      subst hm1; simp [← hn]
    · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔪.1 htop
      have hM0 : M ≠ ⊥ := fun h0 ↦
        nonZeroDivisors.ne_zero 𝔪.2 (by simpa [Ideal.zero_eq_bot, h0] using le_bot_iff.mp (h0 ▸ hle))
      let 𝔮 : (Ideal (𝓞 F))⁰ := ⟨M, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hM0)⟩
      have h𝔮 : 𝔮.1.IsPrime := hM.isPrime
      obtain ⟨e, 𝔞, h𝔪_eq, hnd⟩ := exists_prime_pow_mul_not_dvd h𝔮 𝔪
      have he0 : e ≠ 0 := fun h0 ↦ by
        rw [h0, pow_zero, one_mul] at h𝔪_eq; exact hnd (h𝔪_eq ▸ Ideal.dvd_iff_le.mpr hle)
      have h𝔮_ge : 2 ≤ Ideal.absNorm 𝔮.1 := by
        have h1 : Ideal.absNorm 𝔮.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hM0
        have h2 : Ideal.absNorm 𝔮.1 ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr h𝔮.ne_top
        omega
      have h𝔞_pos : 0 < Ideal.absNorm 𝔞.1 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2))
      have hnorm_eq : Ideal.absNorm 𝔪.1 = Ideal.absNorm 𝔮.1 ^ e * Ideal.absNorm 𝔞.1 := by
        rw [h𝔪_eq, Submonoid.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
      have hqpow_ge : 2 ≤ Ideal.absNorm 𝔮.1 ^ e := h𝔮_ge.trans (Nat.le_self_pow he0 _)
      have hlt : Ideal.absNorm 𝔞.1 < Ideal.absNorm 𝔪.1 := by rw [hnorm_eq]; nlinarith
      have ih_𝔞 := ih _ (hn ▸ hlt) 𝔞 rfl
      have hcop : IsCoprime (𝔮 ^ e).1 𝔞.1 :=
        (SubmonoidClass.coe_pow 𝔮 e).symm ▸ (isCoprime_of_isPrime_not_dvd h𝔮 hnd).pow_left
      have hmul := eisSum_mul_of_coprime (F := F) 1 (f₁ := fun _ ↦ (1 : ℤ)) (f₂ := fun _ ↦ (1 : ℤ))
        (fun _ _ ↦ (mul_one 1).symm) (fun _ _ ↦ (mul_one 1).symm) hcop
      have hpp : eisSum 1 (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) (𝔮 ^ e) = ((e + 1 : ℕ) : ℤ) := by
        rw [eisSum_prime_pow (F := F) 1 (f₁ := fun _ ↦ (1 : ℤ)) (f₂ := fun _ ↦ (1 : ℤ))
          rfl (fun _ _ ↦ (mul_one 1).symm) rfl (fun _ _ ↦ (mul_one 1).symm) h𝔮 e]
        simp
      have hcard (𝔨 : (Ideal (𝓞 F))⁰) :
          eisSum 1 (fun _ ↦ (1 : ℤ)) (fun _ ↦ 1) 𝔨 = ((idealDivisors 𝔨).card : ℤ) := by simp [eisSum]
      have hpow_le : e + 1 ≤ Ideal.absNorm 𝔮.1 ^ e := by
        have h2e : e + 1 ≤ 2 ^ e := by
          clear * -; induction e with
          | zero => simp
          | succ m ihm => have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega); rw [pow_succ]; omega
        exact h2e.trans (Nat.pow_le_pow_left h𝔮_ge e)
      have hle_int : ((idealDivisors 𝔪).card : ℤ) ≤ (Ideal.absNorm 𝔪.1 : ℤ) := by
        rw [← hcard 𝔪, h𝔪_eq, hmul, hpp, hcard 𝔞, Submonoid.coe_mul, map_mul, SubmonoidClass.coe_pow,
          map_pow, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul (by exact_mod_cast hpow_le) (by exact_mod_cast ih_𝔞) (by positivity) (by positivity)
      rw [← hn]; exact_mod_cast hle_int

omit [NumberField.IsTotallyReal F] in
private theorem norm_eisNonconst_le {k : ℤ} (hk : 1 ≤ k) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    ‖eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ 𝔪‖ ≤ (Ideal.absNorm 𝔪.1 : ℝ) ^ k.toNat := by
  unfold eisNonconst eisSum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ 𝔯 ∈ idealDivisors 𝔪,
      ‖charOnIdeal χ₁ (idealDiv 𝔪 𝔯).1 * charOnIdeal χ₂ 𝔯.1 *
        (Ideal.absNorm 𝔯.1 : ℂ) ^ (k - 1).toNat‖ ≤
      (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat := fun 𝔯 h𝔯 ↦ by
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (mem_idealDivisors_iff.mp h𝔯))
    have hm_pos : 0 < Ideal.absNorm 𝔪.1 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2))
    have hle : (Ideal.absNorm 𝔯.1 : ℝ) ≤ Ideal.absNorm 𝔪.1 := by
      exact_mod_cast Nat.le_of_dvd hm_pos hdvd
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖charOnIdeal χ₁ (idealDiv 𝔪 𝔯).1‖ * ‖charOnIdeal χ₂ 𝔯.1‖ *
            (Ideal.absNorm 𝔯.1 : ℝ) ^ (k - 1).toNat
        ≤ (1 * 1) * (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat :=
          mul_le_mul (mul_le_mul (norm_charOnIdeal_le_one χ₁ _) (norm_charOnIdeal_le_one χ₂ _)
            (norm_nonneg _) zero_le_one) (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _)
            (by positivity) (by positivity)
      _ = (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((idealDivisors 𝔪).card : ℝ) ≤ Ideal.absNorm 𝔪.1 := by
    exact_mod_cast card_idealDivisors_le_absNorm 𝔪
  calc ((idealDivisors 𝔪).card : ℝ) * (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat
      ≤ (Ideal.absNorm 𝔪.1 : ℝ) * (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Ideal.absNorm 𝔪.1 : ℝ) ^ ((k - 1).toNat + 1) := by rw [← pow_succ']
    _ = (Ideal.absNorm 𝔪.1 : ℝ) ^ k.toNat := by congr 1; omega

private theorem prod_realEmb_eq_norm' (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ,
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

private theorem absNorm_idealOfPosElem_le (P : PolarizationData F) (cl : NarrowClassGroup F)
    {b : F} (hb : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
    (hbpos : NumberField.IsTotallyPositive b) :
    (Ideal.absNorm (idealOfPosElem P cl b).1 : ℝ) ≤
      ((FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        (∑ w : InfinitePlace F, realEmb w b) ^ Fintype.card (InfinitePlace F) := by
  have hb0 : b ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hbpos (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this
  have hnorm_eq : (Ideal.absNorm (idealOfPosElem P cl b).1 : ℚ) =
      |(Algebra.norm ℚ b : ℚ)| * FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← FractionalIdeal.coeIdeal_absNorm (R := 𝓞 F) (K := F),
      idealOfPosElem_spec P cl hb hb0, map_mul, FractionalIdeal.absNorm_span_singleton]
  have hnorm_real : (Ideal.absNorm (idealOfPosElem P cl b).1 : ℝ) =
      ((FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        |(Algebra.norm ℚ b : ℝ)| := by
    have h' := congrArg (Rat.cast (K := ℝ)) hnorm_eq; push_cast at h'; linarith
  rw [hnorm_real]
  refine mul_le_mul_of_nonneg_left ?_
    (by exact_mod_cast FractionalIdeal.absNorm_nonneg ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
  have hnn : ∀ w : InfinitePlace F, 0 ≤ realEmb w b := fun w ↦
    (NumberField.isTotallyPositive_iff.mp hbpos w (IsTotallyReal.isReal w)).le
  rw [← prod_realEmb_eq_norm', abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ hnn w)]
  have h1 : ∀ s : Finset (InfinitePlace F),
      ∏ w ∈ s, realEmb w b ≤ (∑ v : InfinitePlace F, realEmb v b) ^ s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s hws ih =>
      rw [Finset.prod_insert hws, Finset.card_insert_of_notMem hws, pow_succ']
      exact mul_le_mul (Finset.single_le_sum (fun v _ ↦ hnn v) (Finset.mem_univ w)) ih
        (Finset.prod_nonneg fun _ _ ↦ hnn _) (Finset.sum_nonneg fun _ _ ↦ hnn _)
  exact (h1 Finset.univ).trans_eq (by simp)

private theorem sum_abs_dualEquiv_le' (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      NumberField.IsTotallyPositive b.1 →
      ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w : InfinitePlace F, realEmb w b.1 := by
  let e := basisOfFractionalIdeal F I
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun b hb ↦ ?_⟩
  have hnn (w : InfinitePlace F) : 0 ≤ realEmb w b.1 :=
    (NumberField.isTotallyPositive_iff.mp hb w (IsTotallyReal.isReal w)).le
  have htr (j) : ((dualEquiv I b j : ℤ) : ℝ) = ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
    exact_mod_cast (show ((dualEquiv I b j : ℤ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
      rw [← Rat.cast_intCast, dualEquiv_apply I b j, trace_eq_sum_realEmb, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  calc ∑ j, |(dualEquiv I b j : ℝ)|
      = ∑ j, |∑ w, realEmb w b.1 * realEmb w (e j)| := Finset.sum_congr rfl fun j _ ↦ by rw [htr]
    _ ≤ ∑ j, ∑ w, realEmb w b.1 * |realEmb w (e j)| :=
        Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
          Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)]
    _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w b.1 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ K * ∑ w, realEmb w b.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_right ((Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
            (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)

private theorem summable_exp_neg_abs_pi' {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ι → ℤ ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|)) := by
  classical
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * |(m : ℝ)|)
  have hfn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm],
      hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' m, f m) ^ Fintype.card ι)
    (fun n ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ f m), Finset.prod_const, Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

private theorem summable_pow_mul_exp_neg_trace (P : PolarizationData F) (cl : NarrowClassGroup F)
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun b : {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x} ↦
      (∑ w : InfinitePlace F, realEmb w b.1) ^ m *
        Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1) := by
  let I := periodIdeal P cl
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le' I
  let B := {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x}
  let ι := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}
  let emb : B → ι := fun b ↦ ⟨b.1, (dual_periodIdeal P cl).symm ▸ b.2.1⟩
  have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (congrArg (fun x : ι ↦ x.1) h)
  have hsum_exp : Summable fun b : B ↦ Real.exp (-(c / 2) * ∑ w : InfinitePlace F, realEmb w b.1) := by
    have hdual : Summable fun b : ι ↦ Real.exp (-(c / 2 / K) * ∑ j, |(dualEquiv I b j : ℝ)|) :=
      (dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi' (div_pos (half_pos hc) hK))
    refine (hdual.comp_injective hemb).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun b ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    have h2 : (1 / K) * ∑ j, |(dualEquiv I (emb b) j : ℝ)| ≤ ∑ w, realEmb w b.1 := by
      rw [one_div, inv_mul_le_iff₀ hK]; exact hKb (emb b) b.2.2
    have h3 : c / 2 / K * ∑ j, |(dualEquiv I (emb b) j : ℝ)| ≤ c / 2 * ∑ w, realEmb w b.1 := by
      rw [div_eq_mul_one_div (c / 2) K, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (half_pos hc).le
    change -(c / 2) * ∑ w, realEmb w b.1 ≤ -(c / 2 / K) * ∑ j, |(dualEquiv I (emb b) j : ℝ)|
    linarith
  have hM : ∀ b : B,
      (∑ w : InfinitePlace F, realEmb w b.1) ^ m *
        Real.exp (-c * ∑ w : InfinitePlace F, realEmb w b.1) ≤
      ((m.factorial : ℝ) / (c / 2) ^ m) *
        Real.exp (-(c / 2) * ∑ w : InfinitePlace F, realEmb w b.1) := fun b ↦ by
    set T := ∑ w : InfinitePlace F, realEmb w b.1
    have hT : 0 ≤ T := Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le
    have hexp := Real.pow_div_factorial_le_exp ((c / 2) * T) (by positivity) m
    have hpow : T ^ m ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * T) := by
      rw [mul_pow, div_le_iff₀ (by positivity)] at hexp
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    calc T ^ m * Real.exp (-c * T)
        ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * T) * Real.exp (-c * T) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * T) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact (hsum_exp.mul_left ((m.factorial : ℝ) / (c / 2) ^ m)).of_nonneg_of_le
    (fun b ↦ mul_nonneg (pow_nonneg (Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le) _)
      (Real.exp_pos _).le) hM

theorem heckeEisComp_isHolomorphic (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F) :
    IsHolomorphic (heckeEisComp P k χ₁ χ₂ cl) := by
  classical
  let B := {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x}
  let coeff (b : B) : ℂ := eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl b.1)
  let Λ (b : B) : (InfinitePlace F → ℂ) →L[ℂ] ℂ :=
    (2 * (Real.pi : ℂ) * Complex.I) •
      ∑ w : InfinitePlace F, (realEmb w b.1 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) w
  let f (b : B) (z : InfinitePlace F → ℂ) : ℂ := coeff b * Complex.exp (Λ b z)
  have hcomp_eq : heckeEisComp P k χ₁ χ₂ cl = (normFactor P k cl)⁻¹ • (fun z ↦
      heckeEisAtInftyConst P k χ₁ χ₂ cl + ∑' b : B, coeff b * eF b.1 z) := by ext z; rfl
  rw [hcomp_eq]
  refine IsHolomorphic.smul _ (IsHolomorphic.add (isHolomorphic_const _) ?_)
  have hcongr : Set.EqOn
      (fun z : InfinitePlace F → ℂ ↦ ∑' b : B, coeff b * eF b.1 fun w ↦ UpperHalfPlane.ofComplex (z w))
      (fun z : InfinitePlace F → ℂ ↦ ∑' b : B, f b z) (halfSpaceSet F) := fun z hz ↦
    tsum_congr fun b ↦ by
      simp only [f, coeff, eF, Λ, _root_.smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun w _ ↦ by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
  refine DifferentiableOn.congr (fun z₀ hz₀ ↦ ?_) hcongr
  let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ (z₀ w).im) / 2
  have hδ : 0 < δ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hz₀ w)
  let U : Set (InfinitePlace F → ℂ) := {z | ∀ w, δ < (z w).im}
  have hU_open : IsOpen U := (show U = ⋂ w : InfinitePlace F,
      (fun z : InfinitePlace F → ℂ ↦ (z w).im) ⁻¹' Set.Ioi δ by ext z; simp [U]) ▸
    isOpen_iInter_of_finite fun w ↦ isOpen_Ioi.preimage (Complex.continuous_im.comp (continuous_apply w))
  have hz₀U : z₀ ∈ U := fun w ↦ by
    have hle : 2 * δ ≤ (z₀ w).im := by
      dsimp [δ]; linarith [Finset.inf'_le (fun w : InfinitePlace F ↦ (z₀ w).im) (Finset.mem_univ w)]
    linarith
  let C_t : ℝ := ((FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)
  let d : ℕ := Fintype.card (InfinitePlace F); let M_const : ℝ := C_t ^ k.toNat
  have hM_const : 0 ≤ M_const := by
    dsimp [M_const, C_t]; exact pow_nonneg (by exact_mod_cast FractionalIdeal.absNorm_nonneg ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) _
  let u (b : B) : ℝ := M_const * (∑ w : InfinitePlace F, realEmb w b.1) ^ (d * k.toNat) *
    Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w b.1)
  let u' (b : B) : ℝ := (2 * Real.pi * M_const) * (∑ w : InfinitePlace F, realEmb w b.1) ^ (d * k.toNat + 1) *
    Real.exp (-(2 * Real.pi * δ) * ∑ w : InfinitePlace F, realEmb w b.1)
  have hu : Summable u := by simpa [u, mul_assoc] using
    (summable_pow_mul_exp_neg_trace P cl (d * k.toNat) (by positivity : 0 < 2 * Real.pi * δ)).mul_left M_const
  have hu' : Summable u' := by simpa [u', mul_assoc] using
    (summable_pow_mul_exp_neg_trace P cl (d * k.toNat + 1) (by positivity : 0 < 2 * Real.pi * δ)).mul_left (2 * Real.pi * M_const)
  have hfb_le : ∀ b : B, ∀ z ∈ U, ‖f b z‖ ≤ u b := fun b z hz ↦ by
    have hT_nn : 0 ≤ ∑ w : InfinitePlace F, realEmb w b.1 := Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le
    have hcoeff : ‖coeff b‖ ≤ M_const * (∑ w, realEmb w b.1) ^ (d * k.toNat) :=
      (norm_eisNonconst_le hk χ₁ χ₂ (idealOfPosElem P cl b.1)).trans
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) (absNorm_idealOfPosElem_le P cl b.2.1 b.2.2) _).trans_eq
          (by rw [mul_pow, ← pow_mul]))
    have hexp_re : (Λ b z).re = -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im := by
      have hΛz : Λ b z = 2 * (Real.pi : ℂ) * Complex.I * ∑ w, (realEmb w b.1 : ℂ) * z w := by
        simp [Λ, _root_.smul_apply, sum_apply, smul_eq_mul]
      rw [hΛz, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [Complex.mul_re, Complex.mul_im]
    have hexp_le : ‖Complex.exp (Λ b z)‖ ≤
        Real.exp (-(2 * Real.pi * δ) * ∑ w, realEmb w b.1) := by
      rw [Complex.norm_exp, hexp_re]; refine Real.exp_le_exp.mpr ?_
      have hsum_le : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * (z w).im := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hz w).le
            (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le
      nlinarith [Real.pi_pos]
    calc ‖f b z‖ = ‖coeff b‖ * ‖Complex.exp (Λ b z)‖ := norm_mul _ _
      _ ≤ (M_const * (∑ w, realEmb w b.1) ^ (d * k.toNat)) *
            Real.exp (-(2 * Real.pi * δ) * ∑ w, realEmb w b.1) :=
          mul_le_mul hcoeff hexp_le (norm_nonneg _) (mul_nonneg hM_const (pow_nonneg hT_nn _))
      _ = u b := rfl
  have hΛ_norm : ∀ b : B, ‖Λ b‖ ≤ 2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 := fun b ↦ by
    have hT_nn : 0 ≤ ∑ w : InfinitePlace F, realEmb w b.1 := Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hT_nn) fun v ↦ ?_
    simp only [Λ, _root_.smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hsum_v : ‖∑ w : InfinitePlace F, (realEmb w b.1 : ℂ) * v w‖ ≤
        (∑ w : InfinitePlace F, realEmb w b.1) * ‖v‖ := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hw_nn : 0 ≤ realEmb w b.1 :=
        (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v w) hw_nn
    linarith [mul_le_mul_of_nonneg_left hsum_v (by positivity : 0 ≤ 2 * Real.pi)]
  have hderiv : ∀ b : B, ∀ z : InfinitePlace F → ℂ, HasFDerivAt (f b) (f b z • Λ b) z := fun b z ↦ by
    simpa [f, smul_smul] using
      ((Complex.hasDerivAt_exp (Λ b z)).comp_hasFDerivAt z (Λ b).hasFDerivAt).const_mul (coeff b)
  have hf'_le : ∀ b : B, ∀ z ∈ U, ‖f b z • Λ b‖ ≤ u' b := fun b z hz ↦ by
    have hT_nn : 0 ≤ ∑ w : InfinitePlace F, realEmb w b.1 := Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp b.2.2 w (IsTotallyReal.isReal w)).le
    have hu_nn : 0 ≤ u b := by dsimp [u]; positivity
    calc ‖f b z • Λ b‖ ≤ ‖f b z‖ * ‖Λ b‖ := norm_smul_le _ _
      _ ≤ u b * (2 * Real.pi * ∑ w, realEmb w b.1) :=
          mul_le_mul (hfb_le b z hz) (hΛ_norm b) (norm_nonneg _) hu_nn
      _ = u' b := by dsimp [u, u']; rw [pow_succ]; ring
  have hsum_f : ∀ z ∈ U,
      Tendsto (fun s : Finset B ↦ ∑ b ∈ s, f b z) atTop (𝓝 (∑' b : B, f b z)) := fun z hz ↦
    (Summable.of_norm_bounded hu fun b ↦ hfb_le b z hz).hasSum
  exact (hasFDerivAt_of_tendstoUniformlyOn hU_open (tendstoUniformlyOn_tsum hu' hf'_le)
    (fun s z _ ↦ HasFDerivAt.fun_sum fun b _ ↦ hderiv b z) hsum_f hz₀U).differentiableAt.differentiableWithinAt

end Lib.HilbertModularForms
