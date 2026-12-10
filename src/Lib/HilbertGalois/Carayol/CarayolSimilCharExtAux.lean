module

public import Lib.ClassField.Places.Ideles
public import Lib.ClassField.Places.ValuationSubrings
public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
import Lib.HilbertGalois.Carayol.CarayolSimilCMTypeSheet

/-!
# Auxiliary Lemmas for CM Algebraic Hecke Character Extension

Provides openness, infinite-place, and CM-sheet projection helpers used by
`CarayolSimilCharExt`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma finIdele_inv_mul_at {K : Type} [Field K] [NumberField K]
    (a : (New.𝔸f K)ˣ) (w : New.FinPlace K) : a⁻¹.val w * a.val w = 1 := by
  have h := congrArg (New.evalAt w) (congrArg Units.val (inv_mul_cancel a))
  rw [Units.val_mul, map_mul, Units.val_one, map_one] at h; exact h

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma isOpen_unitCongrAt {E : Type} [Field E] [NumberField E]
    (w : New.FinPlace E) {c : WithZero (Multiplicative ℤ)} (hc : 0 < c) :
    ∃ U : Subgroup (New.𝔸f E)ˣ, IsOpen (U : Set (New.𝔸f E)ˣ) ∧
      ∀ u : (New.𝔸f E)ˣ, u ∈ U ↔ u ∈ New.idelesUnitOff ∅ ∧ Valued.v (u.val w - 1) < c := by
  let U : Subgroup (New.𝔸f E)ˣ :=
    { carrier := {u | u ∈ New.idelesUnitOff ∅ ∧ Valued.v (u.val w - 1) < c}
      one_mem' := ⟨(New.idelesUnitOff ∅).one_mem, by simpa using hc⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨(New.idelesUnitOff ∅).mul_mem ha.1 hb.1, ?_⟩
        have hdecomp : (a * b).val w - 1 = a.val w * (b.val w - 1) + (a.val w - 1) := by
          change a.val w * b.val w - 1 = _; ring
        rw [hdecomp]
        have ha1 : Valued.v (a.val w) = 1 := New.mem_idelesUnitOff.mp ha.1 w (Set.notMem_empty w)
        exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [map_mul, ha1, one_mul]; exact hb.2) ha.2)
      inv_mem' := fun {a} ha ↦ by
        refine ⟨(New.idelesUnitOff ∅).inv_mem ha.1, ?_⟩
        have hdecomp : a⁻¹.val w - 1 = -(a⁻¹.val w) * (a.val w - 1) := by
          linear_combination finIdele_inv_mul_at a w
        have ha1 : Valued.v (a⁻¹.val w) = 1 :=
          New.mem_idelesUnitOff.mp ((New.idelesUnitOff ∅).inv_mem ha.1) w (Set.notMem_empty w)
        rw [hdecomp, map_mul, Valuation.map_neg, ha1, one_mul]; exact ha.2 }
  refine ⟨U, ?_, fun _ ↦ Iff.rfl⟩
  exact (New.isOpen_idelesUnitOff ∅).inter
    ((New.isOpen_v_lt w c).preimage (((New.continuous_evalAt w).comp Units.continuous_val).sub continuous_const))

lemma cmEmbAt_ne_conj_cmEmbAt {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (τ₁ τ₂ : InfinitePlace F) :
    (starRingEnd ℂ).comp (cmEmbAt F d τ₁) ≠ cmEmbAt F d τ₂ := fun h ↦ by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega)
  have hgen := congrFun (congrArg DFunLike.coe h) (sqrtNegDGen F d)
  simp only [RingHom.comp_apply, (cmEmbAt_spec d τ₁).2.1, (cmEmbAt_spec d τ₂).2.1] at hgen
  have him := congrArg Complex.im hgen
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.neg_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul] at him
  linarith [Real.sqrt_pos.mpr hd]

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma infinite_finPlace_charExt (E : Type) [Field E] [NumberField E] :
    Infinite (New.FinPlace E) := by
  refine Infinite.of_not_fintype fun _ ↦ ?_
  let P : ℕ := (∏ w : New.FinPlace E, w.q) + 1
  have hP_gt : 1 < P := by
    have : 0 < ∏ w : New.FinPlace E, w.q := Finset.prod_pos fun w _ ↦ lt_trans zero_lt_one w.one_lt_q
    omega
  obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hP_gt.ne'
  have hI : Ideal.span {(p : 𝓞 E)} ≠ ⊤ := fun htop ↦ by
    have h1 := Ideal.absNorm_eq_one_iff.mpr htop
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank E,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (one_lt_pow₀ hp_pr.one_lt Module.finrank_pos.ne').ne' h1
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hI
  have hM_ne : M ≠ ⊥ := fun hbot ↦
    hp_pr.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hM_le (Ideal.subset_span rfl))))
  let w₀ : New.FinPlace E := ⟨M, hM_max.isPrime, hM_ne⟩
  have hpw₀ : (p : 𝓞 E) ∈ w₀.asIdeal := hM_le (Ideal.subset_span rfl)
  have hq_dvd : p ∣ w₀.q := by
    have : Fact p.Prime := ⟨hp_pr⟩
    rw [w₀.q_eq_pow_inertiaDeg hpw₀]
    exact dvd_pow_self p (fun h0 ↦ w₀.one_lt_q.ne' (by rw [w₀.q_eq_pow_inertiaDeg hpw₀, h0, pow_zero]))
  exact hp_pr.not_dvd_one ((Nat.dvd_add_right (dvd_trans hq_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ w₀)))).mp hp_dvd)

lemma cmCompositum_proj_cmEmbAt {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (τ : InfinitePlace F) :
    InfinitePlace.mk ((cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d))) = τ := by
  conv_rhs => rw [← InfinitePlace.mk_embedding τ]
  congr 1; ext1 c
  rw [RingHom.comp_apply, (cmEmbAt_spec (F := F) d τ).1 c, HilbertModularForms.realEmb,
    InfinitePlace.embedding_of_isReal_apply]

lemma cmCompositum_proj_conj_cmEmbAt {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (τ : InfinitePlace F) :
    InfinitePlace.mk (((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap F (cmCompositum F d))) = τ := by
  have hcomp : ((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap F (cmCompositum F d)) =
      (cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d)) := by
    ext c; change starRingEnd ℂ (cmEmbAt F d τ (algebraMap F (cmCompositum F d) c)) =
      (cmEmbAt F d τ) (algebraMap F (cmCompositum F d) c)
    rw [(cmEmbAt_spec d τ).1, Complex.conj_ofReal]
  rw [hcomp]; exact cmCompositum_proj_cmEmbAt τ

lemma cmCompositum_emb_prod_split {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (f : (cmCompositum F d →+* ℂ) → ℂ) :
    (∏ σ : cmCompositum F d →+* ℂ, f σ) =
      (∏ τ : InfinitePlace F, f (cmEmbAt F d τ)) *
        ∏ τ : InfinitePlace F, f ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
  classical
  let E := cmCompositum F d
  let proj : (E →+* ℂ) → InfinitePlace F := fun σ ↦ InfinitePlace.mk (σ.comp (algebraMap F E))
  have hcm_inj : Function.Injective (cmEmbAt F d : InfinitePlace F → (E →+* ℂ)) :=
    fun τ₁ τ₂ h ↦ by
      have h' := congrArg proj h
      dsimp only [proj] at h'
      rwa [cmCompositum_proj_cmEmbAt, cmCompositum_proj_cmEmbAt] at h'
  have hconj_inj : Function.Injective (fun τ : InfinitePlace F ↦ (starRingEnd ℂ).comp (cmEmbAt F d τ)) :=
    fun τ₁ τ₂ h ↦ by
      have h' := congrArg proj h
      dsimp only [proj] at h'
      rwa [cmCompositum_proj_conj_cmEmbAt, cmCompositum_proj_conj_cmEmbAt] at h'
  have hfilt1 : (Finset.univ.filter fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ)) =
      Finset.image (cmEmbAt F d) Finset.univ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨proj σ, h.symm⟩, fun ⟨τ, hτ⟩ ↦ by rw [← hτ]; exact (congrArg (cmEmbAt F d) (cmCompositum_proj_cmEmbAt τ)).symm⟩
  have hfilt2 : (Finset.univ.filter fun σ : E →+* ℂ ↦ σ ≠ cmEmbAt F d (proj σ)) =
      Finset.image (fun τ ↦ (starRingEnd ℂ).comp (cmEmbAt F d τ)) Finset.univ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hne
      rcases cmCompositum_emb_eq_or_conj (F := F) σ with h | h
      · exact absurd h hne
      · exact ⟨proj σ, h.symm⟩
    · rintro ⟨τ, rfl⟩
      exact cmEmbAt_ne_conj_cmEmbAt τ _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ)),
    hfilt1, hfilt2, Finset.prod_image (fun _ _ _ _ h ↦ hcm_inj h),
    Finset.prod_image (fun _ _ _ _ h ↦ hconj_inj h)]

lemma inducedPrime_below_cmEmbAt {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {σ : cmCompositum F d →+* ℂ} {τ : InfinitePlace F}
    (h : σ = cmEmbAt F d τ ∨ σ = (starRingEnd ℂ).comp (cmEmbAt F d τ)) :
    (New.inducedPrime (p := ℓ) σ).below F = New.inducedPrime (p := ℓ) τ.embedding := by
  ext x
  have h1 : x ∈ ((New.inducedPrime (p := ℓ) σ).below F).asIdeal ↔
      ‖New.ιℓ (σ (algebraMap F (cmCompositum F d) (x : F)))‖ < 1 := by
    change algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) x ∈ (New.inducedPrime (p := ℓ) σ).asIdeal ↔ _
    rw [New.mem_placeOfEmb]; rfl
  have h2 : x ∈ (New.inducedPrime (p := ℓ) τ.embedding).asIdeal ↔ ‖New.ιℓ (τ.embedding (x : F))‖ < 1 :=
    New.mem_placeOfEmb _ _
  have hσx : σ (algebraMap F (cmCompositum F d) (x : F)) = τ.embedding (x : F) := by
    have hre : cmEmbAt F d τ (algebraMap F (cmCompositum F d) (x : F)) = τ.embedding (x : F) := by
      rw [(cmEmbAt_spec d τ).1, HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply]
    rcases h with rfl | rfl
    · exact hre
    · change starRingEnd ℂ (cmEmbAt F d τ (algebraMap F (cmCompositum F d) (x : F))) = _
      rw [hre, show τ.embedding (x : F) = (HilbertModularForms.realEmb τ (x : F) : ℂ) from by
        rw [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply], Complex.conj_ofReal]
  rw [h1, hσx, h2]

end Lib.HilbertGalois.Carayol
