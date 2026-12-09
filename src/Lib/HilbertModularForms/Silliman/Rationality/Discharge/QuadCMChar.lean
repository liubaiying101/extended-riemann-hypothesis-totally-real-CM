module

public import Lib.Analytic.EffectivePIT.QuadraticExclusion
public import Lib.BrumerStark.IwasawaStickelberger
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.Tactic.Lemma

/-!
# Quadratic CM Shifting Characters `F(√(-1))` and `F(√(-3))`

Constructs two coprime primitive totally odd quadratic CM characters `c₁, c₂ : OddQuadShiftChar F`
from `F(√(-1))` (unramified outside `2`) and `F(√(-3))` (unramified outside `3`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  Lib.BrumerStark Lib.EffectivePIT Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
  Lib.Iwasawa
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section QuadraticCM

variable (F : Type) [Field F] [NumberField F]

theorem not_isSquare_neg_natCast [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d) :
    ¬ IsSquare (-(d : F)) := by
  rintro ⟨x, hx⟩
  let w : InfinitePlace F := Classical.arbitrary _
  have h1 : realEmb w (-(d : F)) = -(d : ℝ) := by simp
  have h2 : realEmb w (x * x) = (realEmb w x) ^ 2 := by simp [sq]
  rw [hx, h2] at h1
  have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  linarith [sq_nonneg (realEmb w x)]

theorem isCMField_quadCM {d : ℕ} (hd : 0 < d) [NumberField.IsTotallyReal F] :
    IsCMField (quadFieldOf F (-(d : F))) := by
  let H := quadFieldOf F (-(d : F))
  have hna := not_isSquare_neg_natCast F hd
  have : Algebra.IsQuadraticExtension F H := ⟨finrank_quadFieldOf F hna⟩
  have : IsTotallyComplex H := ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp fun hv ↦ by
    let φ := v.embedding; let α : H := ⟨algSqrt F (-(d : F)), algSqrt_mem_quadFieldOf F _⟩
    have hφ : φ α = ((φ α).re : ℂ) := (Complex.conj_eq_iff_re.mp (by
      simpa [ComplexEmbedding.conjugate] using
        DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)) _)).symm
    have hα2 : α ^ 2 = algebraMap F H (-(d : F)) := Subtype.ext (algSqrt_sq F (-(d : F)))
    have hsqC : (((φ α).re ^ 2 : ℝ) : ℂ) = ((-(d : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← hφ, ← map_pow, hα2]
      simp only [map_neg, map_natCast, Complex.ofReal_neg, Complex.ofReal_natCast]
    have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith [sq_nonneg (φ α).re, Complex.ofReal_injective hsqC]⟩
  exact IsCMField.ofCMExtension F H

theorem quadNontrivialChar_cmConjAut [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d)
    [IsCMField (quadFieldOf F (-(d : F)))] :
    let H := quadFieldOf F (-(d : F))
    let _ : IsAbelianGalois F H := isAbelianGalois_quadFieldOf F (not_isSquare_neg_natCast F hd)
    quadNontrivialChar F (not_isSquare_neg_natCast F hd) (cmConjAut F H) = -1 := by
  classical
  intro H _
  have hna := not_isSquare_neg_natCast F hd
  have hne1 : cmConjAut F H ≠ 1 := fun h1 ↦ by
    let α : H := ⟨algSqrt F (-(d : F)), algSqrt_mem_quadFieldOf F _⟩
    let φ : H →+* ℂ := Classical.arbitrary _
    have hφ : star (φ α) = φ α :=
      (NumberField.IsCMField.complexEmbedding_complexConj (K := H) φ α).symm.trans
        (congrArg φ (congrArg (fun σ : H ≃ₐ[F] H ↦ σ α) h1))
    have hre : φ α = ((φ α).re : ℂ) := (Complex.conj_eq_iff_re.mp (show (starRingEnd ℂ) (φ α) = φ α from hφ)).symm
    have hα2 : α ^ 2 = algebraMap F H (-(d : F)) := Subtype.ext (algSqrt_sq F (-(d : F)))
    have hsqC : (((φ α).re ^ 2 : ℝ) : ℂ) = ((-(d : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← hre, ← map_pow, hα2]
      simp only [map_neg, map_natCast, Complex.ofReal_neg, Complex.ofReal_natCast]
    have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith [sq_nonneg (φ α).re, Complex.ofReal_injective hsqC]
  have hcard : Fintype.card (H ≃ₐ[F] H) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_quadFieldOf F hna]
  have hcover : ∀ σ : H ≃ₐ[F] H, σ = 1 ∨ σ = cmConjAut F H := fun σ ↦ by
    by_contra h; push Not at h
    have h3 : 3 ≤ Fintype.card (H ≃ₐ[F] H) := by
      have hc := Finset.card_le_card (s := ({1, cmConjAut F H, σ} : Finset (H ≃ₐ[F] H)))
        (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [hne1.symm, h.1.symm]),
        Finset.card_pair (Ne.symm h.2)] at hc
      simpa using hc
    omega
  let ρ := quadNontrivialChar F hna
  have hρ_ne : ρ (cmConjAut F H) ≠ 1 := fun hc ↦ quadNontrivialChar_ne_one F hna <|
    MonoidHom.ext fun σ ↦ by
      rcases hcover σ with rfl | rfl
      · exact (map_one ρ).trans (map_one (1 : (H ≃ₐ[F] H) →* ℂˣ)).symm
      · exact hc.trans (map_one (1 : (H ≃ₐ[F] H) →* ℂˣ)).symm
  have hρ_sq : (ρ (cmConjAut F H) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, sq, cmConjAut_mul_self, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hρ_sq with h1 | hm1
  · exact absurd (Units.ext h1) hρ_ne
  · exact Units.ext hm1

theorem quadNontrivialChar_sq_eq_one {a : F} (hna : ¬ IsSquare a)
    (σ : quadFieldOf F a ≃ₐ[F] quadFieldOf F a) :
    quadNontrivialChar F hna σ ^ 2 = 1 := by
  have : IsAbelianGalois F (quadFieldOf F a) := isAbelianGalois_quadFieldOf F hna
  have hcard : Fintype.card (quadFieldOf F a ≃ₐ[F] quadFieldOf F a) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_quadFieldOf F hna]
  rw [← map_pow, ← hcard, pow_card_eq_one, map_one]

private lemma quadCM_nontrivial_aut_neg_sqrt {d : ℕ}
    (σ : quadFieldOf F (-(d : F)) ≃ₐ[F] quadFieldOf F (-(d : F))) (hσ : σ ≠ 1) :
    let α : quadFieldOf F (-(d : F)) := ⟨algSqrt F (-(d : F)), algSqrt_mem_quadFieldOf F _⟩
    σ α = -α := by
  intro α
  have hα2 : α ^ 2 = algebraMap F (quadFieldOf F (-(d : F))) (-(d : F)) :=
    Subtype.ext (algSqrt_sq F (-(d : F)))
  have hσα_sq : (σ α) ^ 2 = α ^ 2 := by rw [← map_pow, hα2, AlgEquiv.commutes]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hσα_sq).resolve_left fun hfix ↦ hσ ?_
  refine AlgEquiv.ext fun x ↦ ?_
  have hgen : Algebra.adjoin F ({α} : Set (quadFieldOf F (-(d : F)))) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ _
    have hInt : IsIntegral F (algSqrt F (-(d : F))) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (-(d : F)), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
        simp [algSqrt_sq]⟩
    have hy' : y ∈ Algebra.adjoin F ({algSqrt F (-(d : F))} : Set (AlgebraicClosure F)) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic]; exact hy
    have himg : Algebra.adjoin F ({algSqrt F (-(d : F))} : Set (AlgebraicClosure F)) =
        (Algebra.adjoin F ({α} : Set (quadFieldOf F (-(d : F))))).map (quadFieldOf F (-(d : F))).val := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [himg] at hy'; obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hy'; exact hz
  have hx_mem : x ∈ Algebra.adjoin F ({α} : Set (quadFieldOf F (-(d : F)))) := by rw [hgen]; trivial
  exact Algebra.adjoin_induction
    (p := fun z _ ↦ σ z = z)
    (fun z hz ↦ by rcases Set.mem_singleton_iff.mp hz with rfl; exact hfix)
    (fun r ↦ σ.commutes r) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
    (fun _ _ _ _ ha hb ↦ by rw [map_mul, ha, hb]) hx_mem

private lemma quadCM_ramified_diff_mem {a : F} (hna : ¬ IsSquare a)
    {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (𝓞 (quadFieldOf F a))}
    [Q.IsPrime] [Q.LiesOver v.asIdeal] (hram : ¬ Algebra.IsUnramifiedAt (𝓞 F) Q)
    (γ₀ : 𝓞 (quadFieldOf F a)) :
    ∃ σ : quadFieldOf F a ≃ₐ[F] quadFieldOf F a, σ ≠ 1 ∧
      ∀ x : 𝓞 (quadFieldOf F a), (x : quadFieldOf F a) = σ (γ₀ : quadFieldOf F a) → γ₀ - x ∈ Q := by
  classical
  let H := quadFieldOf F a
  have : IsAbelianGalois F H := isAbelianGalois_quadFieldOf F hna
  have hmap_ne_bot : Ideal.map (algebraMap (𝓞 F) (𝓞 H)) v.asIdeal ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hbot
    have hmem : algebraMap (𝓞 F) (𝓞 H) x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hxP)
    have hmemH : algebraMap F H (x : F) = 0 := congrArg (fun z : 𝓞 H ↦ (z : H)) hmem
    exact hx0 (by simpa using hmemH)
  have hfin : Module.finrank (𝓞 F) (𝓞 H) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 H) H, finrank_quadFieldOf F hna]
  have hsum_ef : ∑ R : v.asIdeal.primesOver (𝓞 H),
      R.val.ramificationIdx (𝓞 F) * R.val.inertiaDeg (𝓞 F) = 2 := by
    have h := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 F) (S := 𝓞 H) (p := v.asIdeal)
    rwa [hfin] at h
  have hef_pos : ∀ R : v.asIdeal.primesOver (𝓞 H),
      1 ≤ R.val.ramificationIdx (𝓞 F) ∧ 1 ≤ R.val.inertiaDeg (𝓞 F) := fun R ↦ by
    have := R.2.1; have := R.2.2
    have hR_ne : R.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot R.val
    exact ⟨R.val.ramificationIdx_pos_of_isDedekindDomain (R := 𝓞 F) (p := v.asIdeal) hmap_ne_bot,
      R.val.inertiaDeg_pos (𝓞 F)⟩
  let Q0 : v.asIdeal.primesOver (𝓞 H) := ⟨Q, ‹_›, ‹_›⟩
  have hQ_ne1 : Q0.val.ramificationIdx (𝓞 F) ≠ 1 := fun h1 ↦ by
    have hunder : Q.under (𝓞 F) = v.asIdeal := (Ideal.over_def Q v.asIdeal).symm
    have h_ne_bot : Q.under (𝓞 F) ≠ ⊥ := hunder ▸ v.ne_bot
    have : (Q.under (𝓞 F)).IsMaximal := (Ideal.IsPrime.under (𝓞 F) Q).isMaximal h_ne_bot
    have : Finite (𝓞 F ⧸ Q.under (𝓞 F)) := Ideal.finiteQuotientOfFreeOfNeBot _ h_ne_bot
    have : Algebra.HasSeparableResidueFieldsAt (𝓞 F) (𝓞 H) (Q.under (𝓞 F)) := inferInstance
    exact hram (Ideal.ramificationIdx_eq_one_iff.mp h1)
  have he2 : 2 ≤ Q0.val.ramificationIdx (𝓞 F) := by have := (hef_pos Q0).1; omega
  have hterm_le : Q0.val.ramificationIdx (𝓞 F) * Q0.val.inertiaDeg (𝓞 F) ≤ 2 :=
    hsum_ef ▸ Finset.single_le_sum
      (f := fun R : v.asIdeal.primesOver (𝓞 H) ↦ R.val.ramificationIdx (𝓞 F) * R.val.inertiaDeg (𝓞 F))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Q0)
  have hf1 : Q0.val.inertiaDeg (𝓞 F) = 1 := by have := (hef_pos Q0).2; nlinarith
  have huniq : ∀ R : v.asIdeal.primesOver (𝓞 H), R = Q0 := fun R ↦ by
    by_contra hne
    have hpair := Finset.sum_le_sum_of_subset (s := ({Q0, R} : Finset _)) (Finset.subset_univ _)
      (f := fun R' : v.asIdeal.primesOver (𝓞 H) ↦ R'.val.ramificationIdx (𝓞 F) * R'.val.inertiaDeg (𝓞 F))
    rw [Finset.sum_pair (Ne.symm hne), hsum_ef] at hpair
    have := (hef_pos R).1; have := (hef_pos R).2; nlinarith
  have hcard : Nat.card (H ≃ₐ[F] H) = 2 := by rw [IsGalois.card_aut_eq_finrank, finrank_quadFieldOf F hna]
  have hnt : Nontrivial (H ≃ₐ[F] H) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : H ≃ₐ[F] H)
  let σO : 𝓞 H ≃+* 𝓞 H :=
    { toFun := fun z ↦ ⟨σ (z : H), z.2.map ((σ : H ≃ₐ[F] H).restrictScalars ℤ).toAlgHom⟩
      invFun := fun z ↦ ⟨σ.symm (z : H), z.2.map ((σ.symm : H ≃ₐ[F] H).restrictScalars ℤ).toAlgHom⟩
      left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply (z : H))
      right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply (z : H))
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ (x : H) (y : H))
      map_add' := fun x y ↦ Subtype.ext (map_add σ (x : H) (y : H)) }
  have hσO_comm : ∀ r : 𝓞 F, σO (algebraMap (𝓞 F) (𝓞 H) r) = algebraMap (𝓞 F) (𝓞 H) r := fun r ↦
    Subtype.ext (σ.commutes (r : F))
  have hσQ_over : (Ideal.map σO.toRingHom Q).LiesOver v.asIdeal := by
    rw [Ideal.liesOver_iff, Ideal.under_def]; ext r; simp only [Ideal.mem_comap]; constructor
    · intro hr; rw [← hσO_comm r]; rw [(Ideal.liesOver_iff Q v.asIdeal).mp ‹_›, Ideal.under_def] at hr
      exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mp hr)
    · intro hmem
      obtain ⟨y, hy, hyr⟩ := (Ideal.mem_map_iff_of_surjective σO.toRingHom σO.surjective).mp hmem
      rw [(Ideal.liesOver_iff Q v.asIdeal).mp ‹_›, Ideal.under_def]
      exact Ideal.mem_comap.mpr ((σO.injective (hyr.trans (hσO_comm r).symm)) ▸ hy)
  have hσQ_eq : Ideal.map σO.toRingHom Q = Q :=
    congrArg Subtype.val (huniq ⟨Ideal.map σO.toRingHom Q, Ideal.map_isPrime_of_equiv σO, hσQ_over⟩)
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Q.IsMaximal := ‹Q.IsPrime›.isMaximal hQ_ne_bot
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Field (𝓞 H ⧸ Q) := Ideal.Quotient.field Q
  have hfr1 : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 H ⧸ Q) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal Q, hf1]
  have hsurj : Function.Surjective (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 H ⧸ Q)) := by
    have htop : LinearMap.range (Algebra.linearMap (𝓞 F ⧸ v.asIdeal) (𝓞 H ⧸ Q)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 H ⧸ Q)).injective,
        Module.finrank_self, hfr1]
    intro y
    have hy : y ∈ LinearMap.range (Algebra.linearMap (𝓞 F ⧸ v.asIdeal) (𝓞 H ⧸ Q)) := by rw [htop]; trivial
    exact hy
  obtain ⟨rbar, hrbar⟩ := hsurj (Ideal.Quotient.mk Q γ₀)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
  have hdiff : γ₀ - algebraMap (𝓞 F) (𝓞 H) r ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact hrbar.symm
  refine ⟨σ, hσ, fun x hx ↦ ?_⟩
  have hσx : σO γ₀ = x := Subtype.ext hx.symm
  have hσ_diff : x - algebraMap (𝓞 F) (𝓞 H) r ∈ Q := by
    rw [← hσQ_eq, ← hσx, ← hσO_comm r, ← map_sub]; exact Ideal.mem_map_of_mem _ hdiff
  simpa using Q.sub_mem hdiff hσ_diff

omit [NumberField F] in
private lemma mem_under_of_sq_neg_natCast {a : F}
    {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (𝓞 (quadFieldOf F a))} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    {z : 𝓞 (quadFieldOf F a)} (hz : z ∈ Q) {d : ℕ} (hsq : z ^ 2 = -((d : ℕ) : 𝓞 (quadFieldOf F a))) :
    (d : 𝓞 F) ∈ v.asIdeal := by
  have hneg : -((d : ℕ) : 𝓞 (quadFieldOf F a)) ∈ Q := by
    rw [← hsq]; exact Ideal.pow_mem_of_mem Q hz 2 (by norm_num)
  have hdQ : algebraMap (𝓞 F) (𝓞 (quadFieldOf F a)) (d : 𝓞 F) ∈ Q := by
    simpa using Q.neg_mem hneg
  exact ((Ideal.liesOver_iff Q v.asIdeal).mp ‹_›).symm ▸ (Ideal.mem_comap.mpr hdQ)

theorem isUnramifiedIn_quadCM_one [NumberField.IsTotallyReal F]
    {v : HeightOneSpectrum (𝓞 F)} (hv2 : v ∉ primesDividing F 2) :
    Algebra.IsUnramifiedIn (𝓞 (quadFieldOf F (-(1 : ℕ) : F))) v.asIdeal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro Q hQp hQlo; by_contra hram
  let H := quadFieldOf F (-(1 : ℕ) : F)
  let α : H := ⟨algSqrt F (-(1 : ℕ) : F), algSqrt_mem_quadFieldOf F _⟩
  have hα2 : α ^ 2 = -1 := Subtype.ext (by
    change algSqrt F (-(1 : ℕ) : F) ^ 2 = -1; rw [algSqrt_sq, map_neg, Nat.cast_one, map_one])
  let γ₀ : 𝓞 H := ⟨α, isIntegral_trans α ⟨Polynomial.X ^ 2 + (1 : Polynomial ℤ),
    Polynomial.monic_X_pow_add_C 1 two_ne_zero, by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
      hα2, neg_add_cancel]⟩⟩
  have hna := not_isSquare_neg_natCast F one_pos
  obtain ⟨σ, hσ, hmem⟩ := quadCM_ramified_diff_mem F (v := v) hna hram γ₀
  have hσα := quadCM_nontrivial_aut_neg_sqrt F σ hσ
  have h2γ : (2 * γ₀) ^ 2 = -((4 : ℕ) : 𝓞 H) := by
    apply Subtype.ext; change (2 * α) ^ 2 = -4; linear_combination 4 * hα2
  have h4v : (4 : 𝓞 F) ∈ v.asIdeal := mem_under_of_sq_neg_natCast F (v := v)
    (by convert hmem (-γ₀) (by change -α = σ α; rw [hσα]) using 1; ring) h2γ
  exact hv2 (mem_primesDividing.mpr (v.isPrime.mem_of_pow_mem 2 (by convert h4v using 1; norm_num)))

theorem isUnramifiedIn_quadCM_three [NumberField.IsTotallyReal F]
    {v : HeightOneSpectrum (𝓞 F)} (hv3 : v ∉ primesDividing F 3) :
    Algebra.IsUnramifiedIn (𝓞 (quadFieldOf F (-(3 : ℕ) : F))) v.asIdeal := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro Q hQp hQlo; by_contra hram
  let H := quadFieldOf F (-(3 : ℕ) : F)
  let α : H := ⟨algSqrt F (-(3 : ℕ) : F), algSqrt_mem_quadFieldOf F _⟩
  have hα2 : α ^ 2 = -3 := Subtype.ext (by
    change algSqrt F (-(3 : ℕ) : F) ^ 2 = -3; rw [algSqrt_sq, map_neg, map_natCast]; norm_num)
  let ω : H := (1 + α) / 2
  have hω2 : ω ^ 2 - ω + 1 = 0 := by
    apply mul_left_cancel₀ (by norm_num : (4 : H) ≠ 0)
    have h2ω : 2 * ω = 1 + α := mul_div_cancel₀ _ two_ne_zero
    rw [mul_zero]; linear_combination hα2 + (2 * ω - 1 + α) * h2ω
  let Pω : Polynomial ℤ := Polynomial.X ^ 2 + (-Polynomial.X + 1)
  have hPω_monic : Pω.Monic := by
    have hlt : (-Polynomial.X + (1 : Polynomial ℤ)).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
        (by rw [Polynomial.degree_neg, Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num)
        (by rw [Polynomial.degree_one, Polynomial.degree_X_pow]; norm_num))
    exact (Polynomial.monic_X_pow 2).add_of_left hlt
  let ω₀ : 𝓞 H := ⟨ω, isIntegral_trans ω ⟨Pω, hPω_monic, by
    simp only [Pω, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_neg, Polynomial.eval₂_one]; linear_combination hω2⟩⟩
  have hna := not_isSquare_neg_natCast F three_pos
  obtain ⟨σ, hσ, hmem⟩ := quadCM_ramified_diff_mem F (v := v) hna hram ω₀
  have hσα := quadCM_nontrivial_aut_neg_sqrt F σ hσ
  have hσω : σ ω = 1 - ω := by dsimp only [ω]; rw [map_div₀, map_add, map_one, map_ofNat, hσα]; ring
  have h2ω : (2 * ω₀ - 1) ^ 2 = -((3 : ℕ) : 𝓞 H) := by
    apply Subtype.ext; change (2 * ω - 1) ^ 2 = -3
    have h2ω' : 2 * ω - 1 = α := by dsimp only [ω]; ring
    rw [h2ω', hα2]
  have h3v : (3 : 𝓞 F) ∈ v.asIdeal := mem_under_of_sq_neg_natCast F (v := v)
    (by convert hmem (1 - ω₀) (by change 1 - ω = σ ω; rw [hσω]) using 1; ring) h2ω
  exact hv3 (mem_primesDividing.mpr h3v)

end QuadraticCM

section OddChars

/-- Primitive totally odd quadratic character attached to `F(√(-d))/F` unramified outside `S`. -/
structure OddQuadShiftChar (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] where
  H : Type
  [instField : Field H]
  [instNF : NumberField H]
  [instCM : IsCMField H]
  [instAlg : Algebra F H]
  [instAb : IsAbelianGalois F H]
  χG : (H ≃ₐ[F] H) →* ℂˣ
  hχG_odd : χG (cmConjAut F H) = -1
  hχG_sq : ∀ σ, χG σ ^ 2 = 1
  𝔠_adm : (Ideal (𝓞 F))⁰
  hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠_adm)
  S : Finset (HeightOneSpectrum (𝓞 F))
  hsupp_sub : (narrowRayModulus 𝔠_adm).support ⊆ S
  𝔠 : (Ideal (𝓞 F))⁰
  ψ : NarrowRayClassGroup 𝔠 →* ℂˣ
  hhecke : rayCharToMathlibHecke ψ = galCharToHecke F H χG
  h𝔠_dvd : 𝔠.1 ∣ 𝔠_adm.1
  hprim : IsFinitePrimitive ψ
  hodd : IsTotallyOddChar ψ
  hsq : ∀ a, ψ a ^ 2 = 1

attribute [instance] OddQuadShiftChar.instField OddQuadShiftChar.instNF
  OddQuadShiftChar.instCM OddQuadShiftChar.instAlg OddQuadShiftChar.instAb

private def mkOddQuadShiftChar {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (d : ℕ) (hd : 0 < d) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 (quadFieldOf F (-(d : F)))) v.asIdeal) :
    OddQuadShiftChar F := by
  let H := quadFieldOf F (-(d : F))
  haveI : IsCMField H := isCMField_quadCM F hd
  haveI : IsAbelianGalois F H := isAbelianGalois_quadFieldOf F (not_isSquare_neg_natCast F hd)
  let χG := quadNontrivialChar F (not_isSquare_neg_natCast F hd)
  have hex := exists_admissible_modulus_exact (F := F) (H := H) S hS
  let 𝔠_adm := Classical.choose hex
  have hspec := Classical.choose_spec hex
  let η := χG.comp (rayClassArtinMap (narrowRayModulus 𝔠_adm) hspec.1)
  let ψ := rayCharPrimFin η
  have hη_odd : IsTotallyOddChar η :=
    isTotallyOddChar_of_artin hspec.1 (quadNontrivialChar_cmConjAut F hd)
  have hhecke_η : rayCharToMathlibHecke ψ = galCharToHecke F H χG := by
    unfold ψ; rw [hecke_primFin, rayCharToMathlibHecke_comp_artin]
  have hψ_odd : IsTotallyOddChar ψ := fun w ↦ by
    have hof : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 η)) ψ =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠_adm) η := by
      ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) (hecke_primFin η)
    change (HeckeCharacter.ofRayClassCharacter _ ψ).infinityType.realParity w = 1
    rw [hof]; exact hη_odd w
  exact
    { H := H, χG := χG, hχG_odd := quadNontrivialChar_cmConjAut F hd,
      hχG_sq := quadNontrivialChar_sq_eq_one F (not_isSquare_neg_natCast F hd),
      𝔠_adm := 𝔠_adm, hadm := hspec.1, S := S,
      hsupp_sub := fun v hv ↦ (hspec.2 v).mp ((Modulus.mem_support_iff _ v).mp hv),
      𝔠 := finiteConductor0 η, ψ := ψ, hhecke := hhecke_η,
      h𝔠_dvd := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd η)).1,
      hprim := by rw [IsFinitePrimitive, conductor_rayCharPrimFin]; rfl,
      hodd := hψ_odd,
      hsq := fun a ↦ by
        obtain ⟨c, rfl⟩ := rayClassQuotient_surjective (narrowRayModulus (finiteConductor0 η)) a
        have hval := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) hhecke_η
        change (HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 η)) ψ c : ℂ) =
          (χG (ideleClassArtinMap F H c) : ℂ) at hval
        rw [HeckeCharacter.ofRayClassCharacter_apply] at hval
        apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, hval,
          ← Units.val_pow_eq_pow_val, quadNontrivialChar_sq_eq_one F (not_isSquare_neg_natCast F hd),
          Units.val_one] }

theorem exists_coprime_oddQuadShiftChars (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    ∃ (c₁ c₂ : OddQuadShiftChar F), IsCoprime c₁.𝔠.1 c₂.𝔠.1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let c₁ := mkOddQuadShiftChar 1 one_pos (primesDividing F 2) (fun _ ↦ isUnramifiedIn_quadCM_one F)
  let c₂ := mkOddQuadShiftChar 3 three_pos (primesDividing F 3) (fun _ ↦ isUnramifiedIn_quadCM_three F)
  refine ⟨c₁, c₂, isCoprime_of_disjoint_support ?_⟩
  rw [Finset.disjoint_left]; intro v hv₁ hv₂
  have h1 : (2 : 𝓞 F) ∈ v.asIdeal := mem_primesDividing.mp <| c₁.hsupp_sub <|
    (Modulus.mem_support_iff _ v).mpr ((Modulus.mem_support_iff _ v).mp hv₁ |>.trans c₁.h𝔠_dvd)
  have h2 : (3 : 𝓞 F) ∈ v.asIdeal := mem_primesDividing.mp <| c₂.hsupp_sub <|
    (Modulus.mem_support_iff _ v).mpr ((Modulus.mem_support_iff _ v).mp hv₂ |>.trans c₂.h𝔠_dvd)
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    (by convert v.asIdeal.sub_mem h2 h1 using 1; norm_num) isUnit_one)

end OddChars

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
