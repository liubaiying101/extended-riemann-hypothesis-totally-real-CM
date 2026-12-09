module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusEmbeddings
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma

/-!
# Polarization Element Construction via Sign Approximation and CRT

Constructs `α ∈ F` such that `α · (π - star π)` has positive imaginary part at every place of
`Φ_ord`, `α · 𝔡_F ⊆ 𝓞_F`, and `α · 𝔡_F` is coprime to `p` (handling `p ∣ d_F` and `p = 2`).
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Ideal Submodule
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- Existence of `α ∈ F` matching signs of `Im(τ_w(π - star π))`, lying in `𝔡_F⁻¹`, and
generating an ideal `α 𝔡_F` coprime to `(p)`. -/
lemma exists_alpha_good (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) :
    ∃ α : F,
      (∀ w : InfinitePlace F,
        0 < (w.embedding α).re * (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im) ∧
      (∀ d ∈ differentIdeal ℤ (𝓞 F), ∃ x : 𝓞 F, (x : F) = α * d) ∧
      ∃ J : Ideal (𝓞 F), J ⊔ Ideal.span {(p : 𝓞 F)} = ⊤ ∧
        (∀ j ∈ J, ∃ d ∈ differentIdeal ℤ (𝓞 F), (j : F) = α * d) := by
  let t : InfinitePlace F → ℝ := fun w ↦
    if 0 < (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im then 1 else -1
  have ht_im (w : InfinitePlace F) :
      0 < t w * (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im := by
    have him : (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im ≠ 0 := by
      rw [map_sub, ordinaryCMType_star, Complex.star_def, Complex.sub_im, Complex.conj_im]
      intro h0; apply ordinaryCMType_frobRoot_im_ne_zero P hv w; linarith
    dsimp [t]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) him]
  have hb_ex : ∃ b : 𝓞 F, ∀ w : InfinitePlace F, 0 < t w * (w.embedding (b : F)).re := by
    let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
    let vF := NumberField.integralBasis F
    let eF : ι → (InfinitePlace F → ℝ) := fun i w ↦ (w.embedding (vF i)).re
    have hsum_tr (x : F) : ∑ w : InfinitePlace F, (w.embedding x).re = Algebra.trace ℚ F x := by
      have htr : algebraMap ℚ ℂ (Algebra.trace ℚ F x) = ∑ φ : F →+* ℂ, φ x := by
        rw [_root_.trace_eq_sum_embeddings ℂ]
        exact (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm
      have hre := congrArg Complex.re htr
      simp only [eq_ratCast, Complex.ratCast_re, Complex.re_sum] at hre
      rw [hre]
      let eqv : InfinitePlace F ≃ (F →+* ℂ) :=
        ⟨InfinitePlace.embedding, InfinitePlace.mk, InfinitePlace.mk_embedding, fun φ ↦
          NumberField.InfinitePlace.embedding_mk_eq_of_isReal
            (NumberField.IsTotallyReal.complexEmbedding_isReal φ)⟩
      exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
    have hli : LinearIndependent ℝ eF := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have h0 : ∑ w : InfinitePlace F,
          (w.embedding (vF.traceDual j)).re * (∑ i, c i * (w.embedding (vF i)).re) = 0 := by
        have hc' (w : InfinitePlace F) : ∑ i, c i * (w.embedding (vF i)).re = 0 := by
          simpa [eF, Finset.sum_apply] using congrFun hc w
        simp [hc']
      have h1 : ∑ i, c i * ∑ w : InfinitePlace F, (w.embedding (vF.traceDual j * vF i)).re = 0 := by
        calc ∑ i, c i * ∑ w : InfinitePlace F, (w.embedding (vF.traceDual j * vF i)).re
          _ = ∑ i, ∑ w : InfinitePlace F, (w.embedding (vF.traceDual j)).re * (c i * (w.embedding (vF i)).re) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hmul : (w.embedding (vF.traceDual j * vF i)).re =
                (w.embedding (vF.traceDual j)).re * (w.embedding (vF i)).re := by
              rw [map_mul, Complex.mul_re, embedding_im_eq_zero w, embedding_im_eq_zero w, mul_zero, sub_zero]
            rw [hmul]; ring
          _ = ∑ w : InfinitePlace F, (w.embedding (vF.traceDual j)).re * ∑ i, c i * (w.embedding (vF i)).re := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 0 := h0
      simp_rw [hsum_tr, Module.Basis.trace_traceDual_mul] at h1
      simpa only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
    have hcard : Fintype.card ι = Module.finrank ℝ (InfinitePlace F → ℝ) := by
      have hcardF : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
        rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
          NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
      rw [← Module.finrank_eq_card_basis vF, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, Module.finrank_self, mul_one, hcardF]
    let B_F := basisOfLinearIndependentOfCardEqFinrank hli hcard
    let c := B_F.repr t
    let M : ℝ := 1 + ∑ i : ι, ∑ w : InfinitePlace F, |(w.embedding (vF i)).re|
    have hM : 0 < M := by positivity
    have hq_ex (i : ι) : ∃ q : ℚ, |c i - (q : ℝ)| < (2 * M)⁻¹ := by
      obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (by linarith [inv_pos.mpr (by positivity : 0 < 2 * M)] :
        c i - (2 * M)⁻¹ < c i + (2 * M)⁻¹)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_ex
    let y : F := ∑ i : ι, (q i : F) * vF i
    have hy (w : InfinitePlace F) : 0 < t w * (w.embedding y).re := by
      have htw : ∑ i, c i * (w.embedding (vF i)).re = t w := by
        have := congrFun (B_F.sum_repr t) w
        simpa [B_F, eF, c] using this
      have hyw : (w.embedding y).re = ∑ i, (q i : ℝ) * (w.embedding (vF i)).re := by
        simp [y, map_sum, map_mul, map_ratCast]
      have hdiff : |(w.embedding y).re - t w| < 1 / 2 := by
        calc |(w.embedding y).re - t w|
          _ = |∑ i, ((q i : ℝ) - c i) * (w.embedding (vF i)).re| := by
            rw [hyw, ← htw, ← Finset.sum_sub_distrib]
            refine congrArg abs (Finset.sum_congr rfl fun i _ ↦ ?_)
            ring
          _ ≤ ∑ i, |((q i : ℝ) - c i) * (w.embedding (vF i)).re| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |c i - (q i : ℝ)| * |(w.embedding (vF i)).re| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_sub_comm]
          _ ≤ ∑ i, (2 * M)⁻¹ * |(w.embedding (vF i)).re| := by
            gcongr with i; exact (hq i).le
          _ < (2 * M)⁻¹ * M := by
            rw [← Finset.mul_sum]
            refine mul_lt_mul_of_pos_left ?_ (by positivity)
            have hle : ∑ i, |(w.embedding (vF i)).re| ≤
                ∑ i, ∑ w' : InfinitePlace F, |(w'.embedding (vF i)).re| :=
              Finset.sum_le_sum fun i _ ↦
                Finset.single_le_sum (fun w' _ ↦ abs_nonneg ((w'.embedding (vF i)).re)) (Finset.mem_univ w)
            linarith
          _ = 1 / 2 := by field_simp
      have hlt : -1 / 2 < t w * (w.embedding y).re - 1 := by
        have habs : |t w * (w.embedding y).re - 1| = |(w.embedding y).re - t w| := by
          dsimp [t]; split_ifs
          · simp
          · rw [neg_one_mul, show -(w.embedding y).re - 1 = -((w.embedding y).re - (-1)) by ring, abs_neg]
        linarith [(abs_lt.mp (habs.trans_lt hdiff)).1]
      linarith
    let d : ℕ := ∏ i : ι, (q i).den
    have hd : 0 < d := Finset.prod_pos fun i _ ↦ (q i).den_pos
    let b : 𝓞 F := ∑ i : ι, (((d / (q i).den : ℕ) : ℤ) * (q i).num : 𝓞 F) *
      NumberField.RingOfIntegers.basis F i
    refine ⟨b, fun w ↦ ?_⟩
    have hb_eq : (b : F) = (d : F) * y := by
      simp only [b, y, map_sum, map_mul, map_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdvd : (q i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hqeq : (((d / (q i).den : ℕ) : ℤ) * (q i).num : F) = (d : F) * (q i : F) := by
        have hqrat : (((d / (q i).den : ℕ) : ℤ) * (q i).num : ℚ) = (d : ℚ) * q i := by
          rw [Int.cast_natCast,
            Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (q i).den_ne_zero)]
          conv_rhs => rw [← Rat.num_div_den (q i)]
          ring
        exact_mod_cast hqrat
      rw [hqeq, mul_assoc, NumberField.integralBasis_apply]
    have hre_b : (w.embedding (b : F)).re = (d : ℝ) * (w.embedding y).re := by
      rw [hb_eq, map_mul, map_natCast]
      simp [Complex.mul_re]
    rw [hre_b]
    nlinarith [hy w, (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
  obtain ⟨b, hb⟩ := hb_ex
  let D_F := differentIdeal ℤ (𝓞 F)
  have hD_F0 : D_F ≠ ⊥ := differentIdeal_ne_bot
  let N : ℕ := Ideal.absNorm D_F
  have hN0 : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hD_F0
  have hN_dvd : D_F ∣ Ideal.span {(N : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.absNorm_mem D_F)))
  obtain ⟨I, hI_eq⟩ := hN_dvd
  have hI0 : I ≠ ⊥ := fun h ↦ by
    have hsp : Ideal.span {(N : 𝓞 F)} ≠ ⊥ := by simpa using hN0
    rw [hI_eq, h, Ideal.mul_bot] at hsp
    exact hsp rfl
  let p_id : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hp_id0 : p_id ≠ ⊥ := by simpa [p_id] using P.hp.ne_zero
  classical
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
    (Ideal.finite_factors hp_id0).toFinset
  have hx_ex (𝔭 : S) : ∃ x ∈ I, x ∉ I * 𝔭.1.asIdeal := by
    by_contra! hle
    have hfrac : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) * 𝔭.1.asIdeal := by
      rw [← FractionalIdeal.coeIdeal_mul]
      exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr hle
    have hI_frac0 : (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simpa using hI0
    have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 𝔭.1.asIdeal := by
      have hmul : (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (I : FractionalIdeal (𝓞 F)⁰ F) ≤
          (I : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((I : FractionalIdeal (𝓞 F)⁰ F) * 𝔭.1.asIdeal) := by
        gcongr
      rwa [← mul_assoc, inv_mul_cancel₀ hI_frac0, one_mul] at hmul
    rw [← FractionalIdeal.coeIdeal_top, FractionalIdeal.coeIdeal_le_coeIdeal F, top_le_iff] at h1
    exact 𝔭.1.isPrime.ne_top h1
  choose x hxI hx_nmem using hx_ex
  have hcop : Pairwise (Function.onFun IsCoprime fun 𝔭 : S ↦ 𝔭.1.asIdeal) := fun 𝔭 𝔮 hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr <| 𝔭.1.isMaximal.coprime_of_ne 𝔮.1.isMaximal fun heq ↦
      hne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext heq))
  have he_ex (𝔭 : S) : ∃ e : 𝓞 F, ∀ 𝔮 : S, e - (if 𝔮 = 𝔭 then 1 else 0) ∈ 𝔮.1.asIdeal :=
    Ideal.exists_forall_sub_mem_ideal hcop (fun 𝔮 ↦ if 𝔮 = 𝔭 then 1 else 0)
  choose e he using he_ex
  let a₀ : 𝓞 F := ∑ 𝔭 : S, e 𝔭 * x 𝔭
  have ha₀_mem : a₀ ∈ I := Ideal.sum_mem _ fun 𝔭 _ ↦ Ideal.mul_mem_left _ _ (hxI 𝔭)
  have ha₀_nmem (𝔭₀ : S) : a₀ ∉ I * 𝔭₀.1.asIdeal := by
    intro hmem
    have hsub : a₀ - x 𝔭₀ ∈ I * 𝔭₀.1.asIdeal := by
      have hsum : a₀ - x 𝔭₀ = (e 𝔭₀ - 1) * x 𝔭₀ +
          ∑ 𝔭 ∈ Finset.univ.erase 𝔭₀, e 𝔭 * x 𝔭 := by
        have hpart := Finset.add_sum_erase (Finset.univ : Finset S) (fun 𝔭 ↦ e 𝔭 * x 𝔭)
          (Finset.mem_univ 𝔭₀)
        change ∑ 𝔭 : S, e 𝔭 * x 𝔭 - x 𝔭₀ = _
        rw [← hpart]
        ring
      rw [hsum]
      refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun 𝔭 h𝔭 ↦ ?_)
      · rw [mul_comm (e 𝔭₀ - 1) (x 𝔭₀)]
        exact Ideal.mul_mem_mul (hxI 𝔭₀) (by simpa using he 𝔭₀ 𝔭₀)
      · rw [mul_comm (e 𝔭) (x 𝔭)]
        have hne : 𝔭 ≠ 𝔭₀ := Finset.ne_of_mem_erase h𝔭
        exact Ideal.mul_mem_mul (hxI 𝔭) (by simpa [hne.symm] using he 𝔭 𝔭₀)
    exact hx_nmem 𝔭₀ (by simpa using Ideal.sub_mem _ hmem hsub)
  let Q : ℕ := Ideal.absNorm (p_id * I)
  have hQ0 : Q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (mul_ne_zero hp_id0 hI0)
  have hQ_mem : (Q : 𝓞 F) ∈ p_id * I := Ideal.absNorm_mem (p_id * I)
  have hK_ex (w : InfinitePlace F) : ∃ K : ℕ,
      0 < t w * (w.embedding (a₀ : F)).re + (Q : ℝ) * (K : ℝ) * (t w * (w.embedding (b : F)).re) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (- (t w * (w.embedding (a₀ : F)).re) /
      ((Q : ℝ) * (t w * (w.embedding (b : F)).re)))
    refine ⟨K, ?_⟩
    have hpos : 0 < (Q : ℝ) * (t w * (w.embedding (b : F)).re) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)) (hb w)
    have hlt := (div_lt_iff₀ hpos).mp hK
    linarith
  choose Kw hKw using hK_ex
  let K : ℕ := Finset.univ.sup Kw
  let a : 𝓞 F := a₀ + (Q : 𝓞 F) * (K : 𝓞 F) * b
  have ha_mem : a ∈ I := Ideal.add_mem _ ha₀_mem
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_le_right hQ_mem)))
  have ha_nmem (𝔭₀ : S) : a ∉ I * 𝔭₀.1.asIdeal := by
    intro hmem
    have hdiff : (Q : 𝓞 F) * (K : 𝓞 F) * b ∈ I * 𝔭₀.1.asIdeal := by
      have hp_le : p_id ≤ 𝔭₀.1.asIdeal := Ideal.dvd_iff_le.mp ((Ideal.finite_factors hp_id0).mem_toFinset.mp 𝔭₀.2)
      have hQ' : (Q : 𝓞 F) ∈ 𝔭₀.1.asIdeal * I := Ideal.mul_mono_left hp_le hQ_mem
      rw [mul_comm] at hQ'
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hQ')
    exact ha₀_nmem 𝔭₀ (by simpa [a] using Ideal.sub_mem _ hmem hdiff)
  let α : F := (a : F) / (N : F)
  refine ⟨α, fun w ↦ ?_, fun d hd ↦ ?_, ?_⟩
  · have ha_re : 0 < t w * (w.embedding (a : F)).re := by
      have hK_le : (Kw w : ℝ) ≤ K := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ w))
      have hpos : 0 < (Q : ℝ) * (t w * (w.embedding (b : F)).re) :=
        mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ0)) (hb w)
      have ha_eq : (w.embedding (a : F)).re = (w.embedding (a₀ : F)).re +
          (Q : ℝ) * (K : ℝ) * (w.embedding (b : F)).re := by
        simp [a, map_add, map_mul, map_natCast, Complex.mul_re]
      rw [ha_eq]
      nlinarith [hKw w]
    have hα_re : (w.embedding α).re = (w.embedding (a : F)).re / (N : ℝ) := by
      simp [α, map_div₀, map_natCast, Complex.div_re, Complex.natCast_im, Complex.natCast_re]
      field_simp [Nat.cast_ne_zero.mpr hN0]
    have hsign : 0 < t w * (w.embedding α).re := by
      rw [hα_re, mul_div_assoc']
      exact div_pos ha_re (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))
    have ht2 : t w * t w = 1 := by dsimp [t]; split_ifs <;> ring
    have him := ht_im w
    have hprod : (t w * (w.embedding α).re) *
        (t w * (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im) =
        (w.embedding α).re * (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im := by
      linear_combination (w.embedding α).re *
        (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im * ht2
    rw [← hprod]
    exact mul_pos hsign him
  · have had : a * d ∈ Ideal.span {(N : 𝓞 F)} := by
      rw [hI_eq, mul_comm]
      exact Ideal.mul_mem_mul ha_mem hd
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp had
    refine ⟨r, ?_⟩
    have hN_F : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hr' := congrArg (algebraMap (𝓞 F) F) hr
    simp only [map_mul, map_natCast] at hr'
    dsimp [α]
    rw [div_mul_eq_mul_div, eq_div_iff hN_F]
    linear_combination hr'.symm
  · have ha_dvd : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))
    obtain ⟨J, hJ_eq⟩ := ha_dvd
    refine ⟨J, ?_, fun j hj ↦ ?_⟩
    · by_contra hne
      obtain ⟨𝔭, h𝔭_max, hle⟩ := Ideal.exists_le_maximal _ hne
      have hJ_le : J ≤ 𝔭 := le_trans le_sup_left hle
      have hp_le : p_id ≤ 𝔭 := le_trans le_sup_right hle
      have h𝔭0 : 𝔭 ≠ ⊥ := fun h ↦ hp_id0 (le_bot_iff.mp (h ▸ hp_le))
      let 𝔭_spec : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨𝔭, h𝔭_max.isPrime, h𝔭0⟩
      have h𝔭_mem : 𝔭_spec ∈ S := (Ideal.finite_factors hp_id0).mem_toFinset.mpr (Ideal.dvd_iff_le.mpr hp_le)
      have ha_in : a ∈ I * 𝔭 := by
        have := Ideal.mul_mono (le_refl I) hJ_le
        rw [← hJ_eq] at this
        exact this (Ideal.subset_span (Set.mem_singleton a))
      exact ha_nmem ⟨𝔭_spec, h𝔭_mem⟩ ha_in
    · have hj_mem : (N : 𝓞 F) * j ∈ D_F * Ideal.span {a} := by
        rw [hJ_eq, ← mul_assoc, ← hI_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (N : 𝓞 F))) hj
      have h_eq : D_F * Ideal.span {a} = Ideal.span {a} * D_F := mul_comm _ _
      rw [h_eq, Submodule.mem_span_singleton_mul] at hj_mem
      obtain ⟨d, hd, hda⟩ := hj_mem
      refine ⟨d, hd, ?_⟩
      have hN_F : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      have hda' := congrArg (algebraMap (𝓞 F) F) hda
      simp only [map_mul, map_natCast] at hda'
      dsimp [α]
      rw [div_mul_eq_mul_div, eq_div_iff hN_F]
      linear_combination -hda'

end Lib.HilbertModularForms.Geometry.Igusa
