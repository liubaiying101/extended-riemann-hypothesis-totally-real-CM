module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relative norm on narrow ray class groups and split character matching for `F₀ = F(√d)`

Proves `quadNormRayClassMap_idealClass` and `charOnIdeal_quadExtChar_of_split` on top of
`SplitQuadExtensionBase`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.HilbertGalois.Rational TauCeti.GlobalNumberFields Polynomial
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma relNorm_mem_primeTo {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {𝔞 : Ideal (𝓞 (quadExtField F d))} (h𝔞 : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    Ideal.relNorm (𝓞 F) 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
  classical
  obtain ⟨h𝔞0, hsup⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp h𝔞)
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; refine ⟨mt Ideal.relNorm_eq_bot_iff.mp h𝔞0, ?_⟩
  by_contra hne; obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne; have : p.IsPrime := hp.isPrime
  have hprod : Ideal.relNorm (𝓞 F) 𝔞 = ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map (Ideal.relNorm (𝓞 F))).prod := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self h𝔞0, map_multiset_prod]
  have hex : ∀ m : Multiset (Ideal (𝓞 (quadExtField F d))), (m.map (Ideal.relNorm (𝓞 F))).prod ≤ p → ∃ P ∈ m, Ideal.relNorm (𝓞 F) P ≤ p := fun m hm ↦ by
    induction m using Multiset.induction with
    | empty => simp only [Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top] at hm; exact absurd (top_le_iff.mp hm) hp.ne_top
    | cons P m ih => rw [Multiset.map_cons, Multiset.prod_cons] at hm; rcases hp.isPrime.mul_le.mp hm with h1 | h2; exact ⟨P, Multiset.mem_cons_self _ _, h1⟩; obtain ⟨Q, hQ, h2⟩ := ih h2; exact ⟨Q, Multiset.mem_cons_of_mem hQ, h2⟩
  obtain ⟨P, hP, hNP⟩ := hex _ (hprod ▸ le_sup_left.trans hle)
  have hP_max : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP) ((Ideal.mem_normalizedFactors_iff h𝔞0).mp hP).1
  let p' := P.under (𝓞 F); have hp' : p'.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  rw [Ideal.relNorm_eq_pow_of_isMaximal P p'] at hNP
  have hp'_eq : p' = p := hp'.eq_of_le hp.ne_top (hp.isPrime.le_of_pow_le hNP)
  exact hP_max.ne_top (top_le_iff.mp (hsup ▸ sup_le (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    (Ideal.map_le_iff_le_comap.mpr (le_trans (le_sup_right.trans hle) (hp'_eq ▸ le_rfl)))))

theorem quadNormRayClassMap_idealClass [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : d.Prime) (_h2 : Module.finrank F (quadExtField F d) = 2) (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : Ideal (𝓞 (quadExtField F d))) (h𝔞 : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hN : Ideal.relNorm (𝓞 F) 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    quadNormRayClassMap F d 𝔫 (idealClass (narrowRayModulus (quadExtLevel F d 𝔫)) ⟨𝔞, h𝔞⟩) =
      idealClass (narrowRayModulus 𝔫) ⟨Ideal.relNorm (𝓞 F) 𝔞, hN⟩ := by
  classical
  let F₀ := quadExtField F d; let 𝔪₀ := narrowRayModulus (quadExtLevel F d 𝔫); let 𝔪 := narrowRayModulus 𝔫
  have : IsGalois F F₀ := isGalois_quadExtField F d; have hTR₀ : NumberField.IsTotallyReal F₀ := isTotallyReal_quadExtField F hd.pos
  have hprime_mem : ∀ {K : Type} [Field K] [NumberField K] {𝔮 : Modulus K} {p : HeightOneSpectrum (𝓞 K)},
      ¬ p.asIdeal ∣ 𝔮.finitePart → p.asIdeal ∈ integralIdealsPrimeTo 𝔮 := fun {K} _ _ {𝔮} {p} hp ↦ by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; refine ⟨p.ne_bot, ?_⟩; by_contra hne
    exact hp (Ideal.dvd_iff_le.mpr (le_sup_right.trans (p.isMaximal.eq_of_le hne le_sup_left).ge))
  let nw : HeightOneSpectrum (𝓞 F₀) → idealsPrimeTo 𝔪 := fun w ↦
    if h : w.asIdeal ∣ (quadExtLevel F d 𝔫).1 then 1 else
      TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support
        ⟨Ideal.relNorm (𝓞 F) w.asIdeal, relNorm_mem_primeTo F 𝔫 (hprime_mem h)⟩
  let relNF : idealsPrimeTo 𝔪₀ →* idealsPrimeTo 𝔪 :=
    { toFun := fun I ↦ ∏ᶠ w : HeightOneSpectrum (𝓞 F₀), nw w ^ FractionalIdeal.count F₀ w I.1
      map_one' := by simp [FractionalIdeal.count_one]
      map_mul' := fun I J ↦ by
        have hfin : ∀ K : idealsPrimeTo 𝔪₀, (Function.mulSupport fun w ↦ nw w ^ FractionalIdeal.count F₀ w K.1).Finite := fun K ↦
          (FractionalIdeal.finite_factors (K.1 : FractionalIdeal (𝓞 F₀)⁰ F₀)).subset fun w hw h0 ↦
            hw (by dsimp only at hw ⊢; rw [show FractionalIdeal.count F₀ w _ = 0 from h0, zpow_zero])
        rw [← finprod_mul_distrib (hfin I) (hfin J)]
        exact finprod_congr fun w ↦ by rw [Subgroup.coe_mul, Units.val_mul, FractionalIdeal.count_mul F₀ w (Units.ne_zero I.1) (Units.ne_zero J.1), zpow_add] }
  have hrelNF_int : ∀ (𝔟 : Ideal (𝓞 F₀)) (h𝔟 : 𝔟 ∈ integralIdealsPrimeTo 𝔪₀) (hNb : Ideal.relNorm (𝓞 F) 𝔟 ∈ integralIdealsPrimeTo 𝔪),
      relNF (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨𝔟, h𝔟⟩) =
        TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support ⟨Ideal.relNorm (𝓞 F) 𝔟, hNb⟩ := by
    have hprime_case : ∀ (u : HeightOneSpectrum (𝓞 F₀)) (hu : ¬ u.asIdeal ∣ (quadExtLevel F d 𝔫).1),
        relNF (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨u.asIdeal, hprime_mem hu⟩) =
          TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support
            ⟨Ideal.relNorm (𝓞 F) u.asIdeal, relNorm_mem_primeTo F 𝔫 (hprime_mem hu)⟩ := fun u hu ↦ by
      let I := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨u.asIdeal, hprime_mem hu⟩
      have hI_val : (I.1 : FractionalIdeal (𝓞 F₀)⁰ F₀) = (u.asIdeal : FractionalIdeal (𝓞 F₀)⁰ F₀) :=
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ _
      have hc : ∀ w : HeightOneSpectrum (𝓞 F₀), FractionalIdeal.count F₀ w I.1 = if w = u then 1 else 0 := fun w ↦ by
        rw [hI_val]; by_cases hwu : w = u
        · subst hwu; simp [FractionalIdeal.count_self]
        · simp [hwu, FractionalIdeal.count_maximal_coprime F₀ w (Ne.symm hwu)]
      change (∏ᶠ w : HeightOneSpectrum (𝓞 F₀), nw w ^ FractionalIdeal.count F₀ w I.1) = _
      rw [finprod_eq_single _ u fun w hwu ↦ by simp [hc w, hwu], hc u]; simp [nw, hu]
    intro 𝔟 h𝔟 hNb
    have h𝔟0 : 𝔟 ≠ ⊥ := (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp h𝔟)).1
    have hprod : ∀ m : Multiset (Ideal (𝓞 F₀)), (∀ P ∈ m, P.IsPrime ∧ P ≠ ⊥ ∧ ¬ P ∣ (quadExtLevel F d 𝔫).1) →
        ∀ (hm : m.prod ∈ integralIdealsPrimeTo 𝔪₀) (hNm : Ideal.relNorm (𝓞 F) m.prod ∈ integralIdealsPrimeTo 𝔪),
          relNF (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨m.prod, hm⟩) =
            TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support ⟨Ideal.relNorm (𝓞 F) m.prod, hNm⟩ := by
      intro m hm_pr hm hNm
      induction m using Multiset.induction with
      | empty =>
        apply Subtype.ext; apply Units.ext
        have h1 : TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨Multiset.prod 0, hm⟩ = 1 := by
          rw [← map_one (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support)]; congr 1
        rw [h1, map_one, Subgroup.coe_one, Units.val_one, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]; simp [Ideal.one_eq_top]
      | cons P m ih =>
        obtain ⟨hP_pr, hP0, hP_ndvd⟩ := hm_pr P (Multiset.mem_cons_self _ _)
        let w : HeightOneSpectrum (𝓞 F₀) := ⟨P, hP_pr, hP0⟩
        have hm_pr' : ∀ Q ∈ m, Q.IsPrime ∧ Q ≠ ⊥ ∧ ¬ Q ∣ (quadExtLevel F d 𝔫).1 := fun Q hQ ↦ hm_pr Q (Multiset.mem_cons_of_mem hQ)
        have hm' : m.prod ∈ integralIdealsPrimeTo 𝔪₀ := by
          rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
          refine ⟨fun h0 ↦ ?_, by_contra fun hne ↦ ?_⟩
          · obtain ⟨h0', _⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hm); exact h0' (by simp [h0])
          · obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
            have hsup' := (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hm)).2
            exact hq.ne_top (top_le_iff.mp (hsup' ▸ sup_le ((Multiset.prod_cons P m ▸ Ideal.mul_le_right).trans (le_sup_left.trans hle)) (le_sup_right.trans hle)))
        have hNm' : Ideal.relNorm (𝓞 F) m.prod ∈ integralIdealsPrimeTo 𝔪 := relNorm_mem_primeTo F 𝔫 hm'
        have hmul0 : TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨(P ::ₘ m).prod, hm⟩ =
            TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨w.asIdeal, hprime_mem hP_ndvd⟩ *
              TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨m.prod, hm'⟩ := by
          rw [← map_mul]; congr 1; exact Subtype.ext (Multiset.prod_cons P m)
        rw [hmul0, map_mul, hprime_case w hP_ndvd, ih hm_pr' hm' hNm', ← map_mul]
        congr 1; exact Subtype.ext (show Ideal.relNorm (𝓞 F) w.asIdeal * Ideal.relNorm (𝓞 F) m.prod = Ideal.relNorm (𝓞 F) (P ::ₘ m).prod by rw [Multiset.prod_cons, map_mul])
    have hfac := hprod (UniqueFactorizationMonoid.normalizedFactors 𝔟) (fun P hP ↦ by
      have hP0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
      have hP_pr := ((Ideal.mem_normalizedFactors_iff h𝔟0).mp hP).1
      refine ⟨hP_pr, hP0, fun hdvd ↦ ?_⟩
      have hP_max := Ring.DimensionLEOne.maximalOfPrime hP0 hP_pr
      exact hP_max.ne_top (top_le_iff.mp ((Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp h𝔟)).2 ▸
        sup_le (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)) (Ideal.dvd_iff_le.mp hdvd))))
      (by rwa [Ideal.prod_normalizedFactors_eq_self h𝔟0]) (by rwa [Ideal.prod_normalizedFactors_eq_self h𝔟0])
    have h_eq1 : TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨𝔟, h𝔟⟩ =
        TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨(UniqueFactorizationMonoid.normalizedFactors 𝔟).prod, by rwa [Ideal.prod_normalizedFactors_eq_self h𝔟0]⟩ := by
      congr 1; exact Subtype.ext (Ideal.prod_normalizedFactors_eq_self h𝔟0).symm
    have h_eq2 : (⟨Ideal.relNorm (𝓞 F) 𝔟, hNb⟩ : integralIdealsPrimeTo 𝔪) =
        ⟨Ideal.relNorm (𝓞 F) (UniqueFactorizationMonoid.normalizedFactors 𝔟).prod, by rwa [Ideal.prod_normalizedFactors_eq_self h𝔟0]⟩ :=
      Subtype.ext (congrArg (Ideal.relNorm (𝓞 F)) (Ideal.prod_normalizedFactors_eq_self h𝔟0).symm)
    rw [h_eq1, h_eq2]; exact hfac
  have intNorm_sub_mem : ∀ a b : 𝓞 F₀, a - b ∈ (quadExtLevel F d 𝔫).1 →
      Algebra.intNorm (𝓞 F) (𝓞 F₀) a - Algebra.intNorm (𝓞 F) (𝓞 F₀) b ∈ 𝔫.1 := fun a b hab ↦ by
    have h_aut : ∀ σ : F₀ ≃ₐ[F] F₀, RingOfIntegers.mapRingEquiv σ.toRingEquiv a - RingOfIntegers.mapRingEquiv σ.toRingEquiv b ∈ (quadExtLevel F d 𝔫).1 := fun σ ↦ by
      let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv; rw [← map_sub]
      have hmap : (quadExtLevel F d 𝔫).1.map eO.toRingHom = (quadExtLevel F d 𝔫).1 := by
        change (Ideal.map (algebraMap (𝓞 F) (𝓞 F₀)) 𝔫.1).map eO.toRingHom = _
        rw [Ideal.map_map]; congr 1; exact RingHom.ext fun x ↦ RingOfIntegers.ext (σ.commutes (x : F))
      rw [← hmap]; exact Ideal.mem_map_of_mem eO.toRingHom hab
    have hprod_diff : ∀ s : Finset (F₀ ≃ₐ[F] F₀),
        (∏ σ ∈ s, RingOfIntegers.mapRingEquiv σ.toRingEquiv a) - (∏ σ ∈ s, RingOfIntegers.mapRingEquiv σ.toRingEquiv b) ∈ (quadExtLevel F d 𝔫).1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [(quadExtLevel F d 𝔫).1.zero_mem]
      | insert σ s hσ ih =>
        rw [Finset.prod_insert hσ, Finset.prod_insert hσ, show RingOfIntegers.mapRingEquiv σ.toRingEquiv a * (∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv a) -
          RingOfIntegers.mapRingEquiv σ.toRingEquiv b * (∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv b) =
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv a - RingOfIntegers.mapRingEquiv σ.toRingEquiv b) * (∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv a) +
          RingOfIntegers.mapRingEquiv σ.toRingEquiv b * ((∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv a) - (∏ τ ∈ s, RingOfIntegers.mapRingEquiv τ.toRingEquiv b)) by ring]
        exact (quadExtLevel F d 𝔫).1.add_mem ((quadExtLevel F d 𝔫).1.mul_mem_right _ (h_aut σ)) ((quadExtLevel F d 𝔫).1.mul_mem_left _ ih)
    have hint : ∀ z : 𝓞 F₀, algebraMap (𝓞 F) (𝓞 F₀) (Algebra.intNorm (𝓞 F) (𝓞 F₀) z) =
        ∏ σ : F₀ ≃ₐ[F] F₀, RingOfIntegers.mapRingEquiv σ.toRingEquiv z := fun z ↦ by
      apply RingOfIntegers.coe_injective; change algebraMap F F₀ (algebraMap (𝓞 F) F (Algebra.intNorm (𝓞 F) (𝓞 F₀) z)) = _
      rw [Algebra.algebraMap_intNorm (L := F₀), Algebra.norm_eq_prod_automorphisms]; push_cast; rfl
    have hprod := hprod_diff Finset.univ
    rw [← hint a, ← hint b, ← (algebraMap (𝓞 F) (𝓞 F₀)).map_sub] at hprod
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent 𝔪 fun v _ ↦ ?_
    let k := 𝔪.exponent v; obtain ⟨u, _, hu_below⟩ := (New.FinPlace.isPlaceOver_placeOver v).exists_above (L := F₀)
    have : u.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu_below.symm⟩
    let e := u.asIdeal.ramificationIdx (𝓞 F)
    have he0 : e ≠ 0 := fun h0 ↦ by
      have hmul : {w : New.FinPlace F₀ | w.below F = u.below F}.ncard *
          (u.asIdeal.ramificationIdx (𝓞 F) * u.asIdeal.inertiaDeg (𝓞 F)) = Module.finrank F F₀ :=
        New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg u
      rw [show u.asIdeal.ramificationIdx (𝓞 F) = 0 from h0, zero_mul, mul_zero] at hmul
      exact (Module.finrank_pos (R := F) (M := F₀)).ne' hmul.symm
    have h_uval : u.valuation F₀ ((algebraMap F F₀) ((Algebra.intNorm (𝓞 F) (𝓞 F₀) a - Algebra.intNorm (𝓞 F) (𝓞 F₀) b : 𝓞 F) : F)) ≤ WithZero.exp (-(e * k : ℤ)) := by
      have h1 := Ideal.map_mono (Ideal.dvd_iff_le.mp (Modulus.pow_exponent_dvd_finitePart 𝔪 v)) hprod
      rw [Ideal.map_pow] at h1
      have hv_le : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 F₀)) ≤ u.asIdeal ^ e := by
        simpa [e, Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot] using
          (Ideal.le_pow_ramificationIdx' : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 F₀)) ≤ u.asIdeal ^ v.asIdeal.ramificationIdx' u.asIdeal)
      have hmem_uk := (pow_mul u.asIdeal e k ▸ pow_le_pow_left' hv_le k) h1
      change u.valuation F₀ (algebraMap (𝓞 F₀) F₀ (algebraMap (𝓞 F) (𝓞 F₀) _)) ≤ _; rw [valuation_of_algebraMap]
      simpa [Nat.cast_mul] using (intValuation_le_pow_iff_mem u (algebraMap (𝓞 F) (𝓞 F₀) _) (e * k)).mpr hmem_uk
    have h_vl := HeightOneSpectrum.valuation_liesOver F₀ v u ((Algebra.intNorm (𝓞 F) (𝓞 F₀) a - Algebra.intNorm (𝓞 F) (𝓞 F₀) b : 𝓞 F) : F)
    rw [← h_vl] at h_uval
    rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := F)]
    rw [show WithZero.exp (-(e * k : ℤ)) = WithZero.exp (-k : ℤ) ^ e by rw [← WithZero.exp_nsmul]; congr 1; ring] at h_uval
    simpa using (pow_le_pow_iff_left₀ bot_le bot_le he0).mp h_uval
  have hker : ray 𝔪₀ ≤ ((rayClassMk 𝔪).comp relNF).ker := by
    intro I hI; obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hI
    obtain ⟨a, b, xa, xb, ha, hb, hxab⟩ := exists_primeToSubgroup_eq_mul ⟨x, congruenceSubgroup_le_primeToSubgroup 𝔪₀ (mem_congruenceSubgroup.mpr hx)⟩
    have ha_mem : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪₀ := Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_span_singleton_iff.mpr ⟨xa, ha.symm⟩)
    have hb_mem : Ideal.span {b} ∈ integralIdealsPrimeTo 𝔪₀ := Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_span_singleton_iff.mpr ⟨xb, hb.symm⟩)
    have hxb0 : (b : F₀) ≠ 0 := fun h0 ↦ xb.1.ne_zero (by simpa [h0] using hb.symm)
    have hx_div : (x : F₀) = (a : F₀) / (b : F₀) := by
      have h1 : (a : F₀) = (b : F₀) * (x : F₀) := by simpa [ha, hb] using congrArg Units.val (congrArg Subtype.val hxab)
      exact (eq_div_iff hxb0).mpr ((mul_comm (x : F₀) (b : F₀)).trans h1.symm)
    have hI_eq : I = TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨Ideal.span {a}, ha_mem⟩ *
        (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F₀ 𝔪₀.support ⟨Ideal.span {b}, hb_mem⟩)⁻¹ := by
      apply Subtype.ext; apply Units.ext; rw [← hxI, coe_toPrincipalIdeal, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      simp only [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coeIdeal_span_singleton]
      rw [FractionalIdeal.spanSingleton_inv, ← map_mul, ← div_eq_mul_inv, hx_div]
    let nx : Fˣ := Units.mk0 (Algebra.norm F (x : F₀)) ((Algebra.norm_ne_zero_iff (R := F) (S := F₀)).mpr x.ne_zero)
    have hNa : Ideal.relNorm (𝓞 F) (Ideal.span {a}) ∈ integralIdealsPrimeTo 𝔪 := relNorm_mem_primeTo F 𝔫 ha_mem
    have hNb : Ideal.relNorm (𝓞 F) (Ideal.span {b}) ∈ integralIdealsPrimeTo 𝔪 := relNorm_mem_primeTo F 𝔫 hb_mem
    have hrelI : (relNF I).1 = toPrincipalIdeal (𝓞 F) F nx := by
      apply Units.ext; rw [hI_eq, map_mul, map_inv, hrelNF_int _ ha_mem hNa, hrelNF_int _ hb_mem hNb]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, Ideal.relNorm_singleton,
        FractionalIdeal.coeIdeal_span_singleton, coe_toPrincipalIdeal]
      rw [FractionalIdeal.spanSingleton_inv, ← map_mul, ← div_eq_mul_inv]
      congr 1; simp only [nx, Units.val_mk0, Algebra.algebraMap_intNorm (L := F₀), hx_div]
      symm; rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, rayClassMk_eq_one_iff, mem_ray_iff]
    refine ⟨nx, isCongrOne_iff.mpr ⟨fun v hv ↦ ?_, fun w _ ↦ ?_⟩, hrelI.symm⟩
    · have hsub_mem : a - b ∈ 𝔪₀.finitePart := Modulus.mem_finitePart_of_forall_mem_pow_exponent 𝔪₀ fun w hw ↦ by
        rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := F₀)]
        have hsub : (a : F₀) - (b : F₀) = (b : F₀) * ((x : F₀) - 1) := by rw [hx_div]; field_simp [hxb0]
        have hvb : w.valuation F₀ (b : F₀) = 1 := by
          change w.valuation F₀ (algebraMap (𝓞 F₀) F₀ b) = 1; rw [hb]; exact mem_primeToSubgroup.mp xb.2 w hw
        change w.valuation F₀ ((a : F₀) - (b : F₀)) ≤ _; rw [hsub, map_mul, hvb, one_mul]; exact hx.valuation_sub_one_le hw
      have hdiff_mem : Algebra.intNorm (𝓞 F) (𝓞 F₀) a - Algebra.intNorm (𝓞 F) (𝓞 F₀) b ∈ 𝔫.1 := intNorm_sub_mem a b hsub_mem
      have hnb0 : (Algebra.intNorm (𝓞 F) (𝓞 F₀) b : F) ≠ 0 := by
        change algebraMap (𝓞 F) F (Algebra.intNorm (𝓞 F) (𝓞 F₀) b) ≠ 0
        rw [Algebra.algebraMap_intNorm (L := F₀)]; exact (Algebra.norm_ne_zero_iff (R := F) (S := F₀)).mpr hxb0
      have hval_b : v.valuation F (Algebra.intNorm (𝓞 F) (𝓞 F₀) b : F) = 1 := by
        change v.valuation F (algebraMap (𝓞 F) F _) = 1; rw [valuation_of_algebraMap, intValuation_eq_one_iff]
        intro hmem; have hsup := (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hNb)).2
        rw [Ideal.relNorm_singleton] at hsup
        exact v.isPrime.ne_top (top_le_iff.mp (hsup ▸ sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) (Ideal.dvd_iff_le.mp hv)))
      have hnx_sub : (nx : F) - 1 = ((Algebra.intNorm (𝓞 F) (𝓞 F₀) a - Algebra.intNorm (𝓞 F) (𝓞 F₀) b : 𝓞 F) : F) / (Algebra.intNorm (𝓞 F) (𝓞 F₀) b : F) := by
        have hna : algebraMap (𝓞 F) F (Algebra.intNorm (𝓞 F) (𝓞 F₀) a) = Algebra.norm F (a : F₀) := Algebra.algebraMap_intNorm (L := F₀) a
        have hnb : algebraMap (𝓞 F) F (Algebra.intNorm (𝓞 F) (𝓞 F₀) b) = Algebra.norm F (b : F₀) := Algebra.algebraMap_intNorm (L := F₀) b
        have hnx_val : (nx : F) = Algebra.norm F (a : F₀) / Algebra.norm F (b : F₀) := by
          change Algebra.norm F (x : F₀) = _; rw [hx_div, div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv]
        rw [hnx_val, ← hna, ← hnb]
        change (Algebra.intNorm (𝓞 F) (𝓞 F₀) a : F) / (Algebra.intNorm (𝓞 F) (𝓞 F₀) b : F) - 1 = _
        push_cast; field_simp [hnb0]
      rw [hnx_sub, map_div₀, hval_b, div_one]
      change v.valuation F (algebraMap (𝓞 F) F _) ≤ _
      rw [valuation_of_algebraMap, intValuation_le_pow_iff_mem]
      exact Ideal.dvd_iff_le.mp (Modulus.pow_exponent_dvd_finitePart 𝔪 v) hdiff_mem
    · have hαpos : NumberField.IsTotallyPositive (x : F₀) := NumberField.isTotallyPositive_iff.mpr fun w _ ↦
        hx.pos (w := ⟨w, (NumberField.isTotallyReal_iff (K := F₀)).mp hTR₀ w⟩) (mem_narrowModulus_infinitePart _)
      let _ : Algebra F ℂ := w.1.embedding.toAlgebra
      have hnorm_c : w.1.embedding (nx : F) = ∏ φ : F₀ →ₐ[F] ℂ, φ (x : F₀) := Algebra.norm_eq_prod_embeddings F ℂ (x : F₀)
      have hφ_pos : ∀ φ : F₀ →ₐ[F] ℂ, ∃ r : ℝ, 0 < r ∧ φ (x : F₀) = (r : ℂ) := fun φ ↦ by
        let wφ := InfinitePlace.mk φ.toRingHom; have hwφ : wφ.IsReal := (NumberField.isTotallyReal_iff (K := F₀)).mp hTR₀ wφ
        have hemb_eq : wφ.embedding = φ.toRingHom := by
          rcases InfinitePlace.mk_eq_iff.mp wφ.mk_embedding with h | h; exact h; exact (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hwφ)).symm.trans h
        refine ⟨InfinitePlace.embedding_of_isReal hwφ (x : F₀), (NumberField.isTotallyPositive_iff.mp hαpos) wφ hwφ, ?_⟩
        rw [InfinitePlace.embedding_of_isReal_apply, hemb_eq]; rfl
      choose r hr_pos hr_eq using hφ_pos
      have hc : ((InfinitePlace.embedding_of_isReal w.property (nx : F) : ℝ) : ℂ) = ((∏ φ : F₀ →ₐ[F] ℂ, r φ : ℝ) : ℂ) := by
        rw [InfinitePlace.embedding_of_isReal_apply, hnorm_c, Complex.ofReal_prod]; exact Finset.prod_congr rfl fun φ _ ↦ hr_eq φ
      rw [Complex.ofReal_injective hc]; exact Finset.prod_pos fun φ _ ↦ hr_pos φ
  have hex : ∃ φ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →* NarrowRayClassGroup 𝔫,
      ∀ (𝔞' : Ideal (𝓞 F₀)) (h𝔞' : 𝔞' ∈ integralIdealsPrimeTo 𝔪₀) (hN' : Ideal.relNorm (𝓞 F) 𝔞' ∈ integralIdealsPrimeTo 𝔪),
        φ (idealClass 𝔪₀ ⟨𝔞', h𝔞'⟩) = idealClass 𝔪 ⟨Ideal.relNorm (𝓞 F) 𝔞', hN'⟩ :=
    ⟨rayClassLift ((rayClassMk 𝔪).comp relNF) hker, fun 𝔞' h𝔞' hN' ↦ by
      rw [idealClass_apply, rayClassLift_rayClassMk, MonoidHom.comp_apply, hrelNF_int 𝔞' h𝔞' hN', ← idealClass_apply]⟩
  exact Classical.epsilon_spec hex 𝔞 h𝔞 hN

/-- On every degree-1 prime `w` (`w.q = (w.below F).q`) not dividing `𝔫`, `quadExtChar` agrees with
`ψ` on `w.below F`. -/
theorem charOnIdeal_quadExtChar_of_split [NumberField.IsTotallyReal F]
    {A : Type*} [CommRing A] {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (w : New.FinPlace (quadExtField F d)) (hw : ¬ (w.below F).asIdeal ∣ 𝔫.1)
    (hq : w.q = (w.below F).q) :
    charOnIdeal (quadExtChar F d 𝔫 ψ) w.asIdeal = charOnIdeal ψ (w.below F).asIdeal := by
  classical
  have hmem_F : ∀ {K : Type} [Field K] [NumberField K] {𝔪 : Modulus K} {p : HeightOneSpectrum (𝓞 K)},
      ¬ p.asIdeal ∣ 𝔪.finitePart → p.asIdeal ∈ integralIdealsPrimeTo 𝔪 := fun {K} _ _ {𝔪} {p} hp ↦ by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; refine ⟨p.ne_bot, ?_⟩; by_contra hne
    exact hp (Ideal.dvd_iff_le.mpr (le_sup_right.trans (p.isMaximal.eq_of_le hne le_sup_left).ge))
  have hw_mem : w.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)) :=
    hmem_F (quadExtLevel_not_dvd_of_below_not_dvd F d 𝔫 w hw)
  have hb_mem : (w.below F).asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := hmem_F hw
  have hN_eq : Ideal.relNorm (𝓞 F) w.asIdeal = (w.below F).asIdeal := by
    have hpow := Ideal.absNorm_pow_inertiaDeg (w.below F).asIdeal w.asIdeal; rw [← New.FinPlace.q, ← New.FinPlace.q, hq] at hpow
    have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.pow_right_injective (w.below F).one_lt_q (hpow.trans (pow_one _).symm)
    rw [Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.below F).asIdeal, hf1, pow_one]
  have hN_mem : Ideal.relNorm (𝓞 F) w.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := hN_eq ▸ hb_mem
  simp only [charOnIdeal, hw_mem, hb_mem, ↓reduceDIte, quadExtChar, MonoidHom.comp_apply,
    quadNormRayClassMap_idealClass F hd h2 𝔫 w.asIdeal hw_mem hN_mem]
  rw [show (⟨Ideal.relNorm (𝓞 F) w.asIdeal, hN_mem⟩ : integralIdealsPrimeTo (narrowRayModulus 𝔫)) =
    ⟨(w.below F).asIdeal, hb_mem⟩ from Subtype.ext hN_eq]

end Lib.HilbertGalois
