module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QuadCMChar
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.ShiftFormBdd
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.Tactic.Lemma

/-!
# Odd Quadratic Shifting Character Coprime to Any Given Ideal (`CoprimeOddShiftChar`)

Constructs, for any nonzero integral ideal `I : (Ideal (𝓞 F))⁰` of a totally real field `F`,
a primitive totally odd quadratic CM character `c : OddQuadShiftChar F` whose finite conductor
`c.𝔠` is coprime to `I` (via `F(√(-(4 * absNorm I - 1)))`), together with an odd-weight
`ℚ`-rational Eisenstein shift form `H_sh` of level `c.𝔠`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
  Lib.BrumerStark Lib.EffectivePIT Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
  Lib.Iwasawa
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section CoprimeOddChar

variable {F : Type} [Field F] [NumberField F]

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
    rw [himg] at hy'; obtain ⟨z, hz, hzeq⟩ := Subalgebra.mem_map.mp hy'
    exact (Subtype.ext hzeq : z = ⟨y, hy⟩) ▸ hz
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
  have : FiniteDimensional F H := Module.finite_of_finrank_pos (by rw [finrank_quadFieldOf F hna]; norm_num)
  have : FiniteDimensional ℚ H := Module.Finite.trans F H
  have hmap_ne_bot : Ideal.map (algebraMap (𝓞 F) (𝓞 H)) v.asIdeal ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hbot
    have hmem : algebraMap (𝓞 F) (𝓞 H) x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hxP)
    exact hx0 (Subtype.ext ((algebraMap F H).injective
      ((congrArg Subtype.val hmem).trans (map_zero (algebraMap F H)).symm)))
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
    have h_ne_bot : Q.under (𝓞 F) ≠ ⊥ := (Ideal.over_def Q v.asIdeal).symm ▸ v.ne_bot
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
    exact LinearMap.range_eq_top.mp htop
  obtain ⟨rbar, hrbar⟩ := hsurj (Ideal.Quotient.mk Q γ₀)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
  have hdiff : γ₀ - algebraMap (𝓞 F) (𝓞 H) r ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact hrbar.symm
  refine ⟨σ, hσ, fun x hx ↦ ?_⟩
  have hσx : σO γ₀ = x := Subtype.ext hx.symm
  have hσ_diff : x - algebraMap (𝓞 F) (𝓞 H) r ∈ Q := by
    rw [← hσQ_eq, ← hσx, ← hσO_comm r, ← map_sub]; exact Ideal.mem_map_of_mem _ hdiff
  simpa using Q.sub_mem hdiff hσ_diff

private lemma isUnramifiedIn_quadCM_fourMSubOne [NumberField.IsTotallyReal F]
    {M : ℕ} (hM : 1 ≤ M) {v : HeightOneSpectrum (𝓞 F)}
    (hv : ((4 * M - 1 : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 (quadFieldOf F (-((4 * M - 1 : ℕ) : F)))) v.asIdeal := by
  let d : ℕ := 4 * M - 1
  have hd : 3 ≤ d := by dsimp [d]; omega
  intro Q hQp hQlo; by_contra hram
  let H := quadFieldOf F (-(d : F))
  have : CharZero H := RingHom.charZero H.val.toRingHom
  let α : H := ⟨algSqrt F (-(d : F)), algSqrt_mem_quadFieldOf F _⟩
  have hα2 : α ^ 2 = -(d : H) := Subtype.ext (by
    change algSqrt F (-(d : F)) ^ 2 = -((d : ℕ) : AlgebraicClosure F)
    rw [algSqrt_sq, map_neg]; norm_cast)
  let ω : H := (1 + α) / 2
  have hω2 : ω ^ 2 - ω + (M : H) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (4 : H) ≠ 0)
    have h2ω : 2 * ω = 1 + α := mul_div_cancel₀ _ two_ne_zero
    have hdM : (d : H) + 1 = 4 * (M : H) := by
      have : d + 1 = 4 * M := by dsimp [d]; omega
      exact_mod_cast this
    calc 4 * (ω ^ 2 - ω + (M : H)) = (2 * ω - 1) ^ 2 - 1 + 4 * (M : H) := by ring
      _ = α ^ 2 - 1 + ((d : H) + 1) := by rw [show 2 * ω - 1 = α by linear_combination h2ω, hdM]
      _ = 4 * 0 := by linear_combination hα2
  let Pω : Polynomial ℤ := Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C (M : ℤ))
  have hPω_monic : Pω.Monic := by
    have hlt : (-Polynomial.X + Polynomial.C (M : ℤ)).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
        (by rw [Polynomial.degree_neg, Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num)
        ((Polynomial.degree_C_le).trans_lt (by rw [Polynomial.degree_X_pow]; norm_num)))
    exact (Polynomial.monic_X_pow 2).add_of_left hlt
  let ω₀ : 𝓞 H := ⟨ω, isIntegral_trans ω ⟨Pω, hPω_monic, by
    simpa [Pω] using by linear_combination hω2⟩⟩
  have hna := not_isSquare_neg_natCast F (by omega : 0 < d)
  obtain ⟨σ, hσ, hmem⟩ := quadCM_ramified_diff_mem (v := v) hna hram ω₀
  have hσα := quadCM_nontrivial_aut_neg_sqrt σ hσ
  have hσω : σ ω = 1 - ω := by dsimp only [ω]; rw [map_div₀, map_add, map_one, map_ofNat, hσα]; ring
  have h2ω : (2 * ω₀ - 1) ^ 2 = -(d : 𝓞 H) := by
    apply Subtype.ext; change (2 * ω - 1) ^ 2 = -(d : H)
    have h2ω' : 2 * ω - 1 = α := by dsimp only [ω]; ring
    rw [h2ω', hα2]
  have hmemQ : 2 * ω₀ - 1 ∈ Q := by convert hmem (1 - ω₀) (by change 1 - ω = σ ω; rw [hσω]) using 1; ring
  have hneg : -(d : 𝓞 H) ∈ Q := by rw [← h2ω]; exact Ideal.pow_mem_of_mem Q hmemQ 2 (by norm_num)
  have hdQ : algebraMap (𝓞 F) (𝓞 H) (d : 𝓞 F) ∈ Q := by simpa using Q.neg_mem hneg
  have hdv : (d : 𝓞 F) ∈ v.asIdeal :=
    ((Ideal.liesOver_iff Q v.asIdeal).mp hQlo).symm ▸ Ideal.mem_comap.mpr hdQ
  exact hv hdv

/-- Constructs a primitive totally odd quadratic CM character `c : OddQuadShiftChar F` whose
finite conductor `c.𝔠` is coprime to any given nonzero integral ideal `I`. -/
theorem exists_oddQuadShiftChar_coprime [NumberField.IsTotallyReal F] (I : (Ideal (𝓞 F))⁰) :
    ∃ c : OddQuadShiftChar F, IsCoprime c.𝔠.1 I.1 := by
  classical
  let M : ℕ := Ideal.absNorm I.1
  have hM : 1 ≤ M := Ideal.absNorm_pos_of_nonZeroDivisors I
  let d : ℕ := 4 * M - 1
  have hd : 0 < d := by dsimp [d]; omega
  let H := quadFieldOf F (-(d : F))
  have : IsCMField H := isCMField_quadCM F hd
  have : IsAbelianGalois F H := isAbelianGalois_quadFieldOf F (not_isSquare_neg_natCast F hd)
  let χG := quadNontrivialChar F (not_isSquare_neg_natCast F hd)
  let S : Finset (HeightOneSpectrum (𝓞 F)) :=
    (narrowRayModulus (⟨Ideal.span {(d : 𝓞 F)}, mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; omega)⟩ :
      (Ideal (𝓞 F))⁰)).support
  have hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := by
    intro v hv
    refine isUnramifiedIn_quadCM_fourMSubOne hM fun hmem ↦ hv ?_
    rw [Modulus.mem_support_iff]; exact Ideal.dvd_span_singleton.mpr hmem
  obtain ⟨𝔠_adm, hadm, hsupp⟩ := exists_admissible_modulus_exact (F := F) (H := H) S hS
  let η := χG.comp (rayClassArtinMap (narrowRayModulus 𝔠_adm) hadm)
  let ψ := rayCharPrimFin η
  have hη_odd : IsTotallyOddChar η :=
    isTotallyOddChar_of_artin hadm (quadNontrivialChar_cmConjAut F hd)
  have hhecke_η : rayCharToMathlibHecke ψ = galCharToHecke F H χG := by
    unfold ψ; rw [hecke_primFin, rayCharToMathlibHecke_comp_artin]
  have hψ_odd : IsTotallyOddChar ψ := fun w ↦ by
    have hof : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 η)) ψ =
        HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠_adm) η := by
      ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) (hecke_primFin η)
    change (HeckeCharacter.ofRayClassCharacter _ ψ).infinityType.realParity w = 1
    rw [hof]; exact hη_odd w
  let c : OddQuadShiftChar F :=
    { H := H, χG := χG, hχG_odd := quadNontrivialChar_cmConjAut F hd,
      hχG_sq := quadNontrivialChar_sq_eq_one F (not_isSquare_neg_natCast F hd),
      𝔠_adm := 𝔠_adm, hadm := hadm, S := S,
      hsupp_sub := fun v hv ↦ (hsupp v).mp ((Modulus.mem_support_iff _ v).mp hv),
      𝔠 := finiteConductor0 η, ψ := ψ, hhecke := hhecke_η,
      h𝔠_dvd := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd η)).1,
      hprim := by rw [IsFinitePrimitive, conductor_rayCharPrimFin]; rfl,
      hodd := hψ_odd,
      hsq := fun a ↦ by
        obtain ⟨q, rfl⟩ := rayClassQuotient_surjective (narrowRayModulus (finiteConductor0 η)) a
        have hval := congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f q) hhecke_η
        change (HeckeCharacter.ofRayClassCharacter (narrowRayModulus (finiteConductor0 η)) ψ q : ℂ) =
          (χG (ideleClassArtinMap F H q) : ℂ) at hval
        rw [HeckeCharacter.ofRayClassCharacter_apply] at hval
        apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one, hval,
          ← Units.val_pow_eq_pow_val, quadNontrivialChar_sq_eq_one F (not_isSquare_neg_natCast F hd),
          Units.val_one] }
  refine ⟨c, isCoprime_of_disjoint_support ?_⟩
  rw [Finset.disjoint_left]; intro v hvc hvI
  have hvS : v ∈ S := c.hsupp_sub <|
    (Modulus.mem_support_iff _ v).mpr ((Modulus.mem_support_iff _ v).mp hvc |>.trans c.h𝔠_dvd)
  have hd_mem : (d : 𝓞 F) ∈ v.asIdeal := Ideal.dvd_span_singleton.mp ((Modulus.mem_support_iff _ v).mp hvS)
  have hv_dvd_I : v.asIdeal ∣ I.1 := (Modulus.mem_support_iff _ v).mp hvI
  have hnorm_v_dvd_M : Ideal.absNorm v.asIdeal ∣ M := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv_dvd_I)
  have hnorm_v_dvd_d : Ideal.absNorm v.asIdeal ∣ d ^ Module.finrank ℚ F := by
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem))
    have hq_norm : Algebra.norm ℤ (d : 𝓞 F) = (d : ℤ) ^ Module.finrank ℚ F := by
      apply Int.cast_injective (α := ℚ)
      rw [Algebra.coe_norm_int, show ((d : 𝓞 F) : F) = algebraMap ℚ F (d : ℚ) by simp, Algebra.norm_algebraMap]
      push_cast; simp
    simpa [Ideal.absNorm_span_singleton, hq_norm, Int.natAbs_pow, Int.natAbs_natCast] using hdvd
  have hcop_dM : Nat.Coprime d M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg_dvd : Nat.gcd d M ∣ 1 := by
      have hg1 := Nat.gcd_dvd_left d M
      have hg2 := Nat.gcd_dvd_right d M
      rw [show (1 : ℕ) = 4 * M - d by dsimp [d]; omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hg2 4) hg1
    exact Nat.eq_one_of_dvd_one hg_dvd
  have hcop_pow : Nat.Coprime (d ^ Module.finrank ℚ F) M := hcop_dM.pow_left _
  have hv1 : Ideal.absNorm v.asIdeal ∣ 1 := hcop_pow ▸ Nat.dvd_gcd hnorm_v_dvd_d hnorm_v_dvd_M
  exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (Nat.eq_one_of_dvd_one hv1))

end CoprimeOddChar

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
