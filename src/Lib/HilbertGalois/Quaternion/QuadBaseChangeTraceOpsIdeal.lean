module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsNorm
import Lib.ClassField.Places.ValuationSubrings
import Lib.HilbertGalois.Quaternion.SplitQuadExtension
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Fractional-ideal compatibility of `quadNormIdele` with `quadNormRayClassMap`

Proves:
* `adicOrd_quadNormIdele_eq_sum`: `adicOrd (quadNormIdele x) v = ∑_{w ∣ v} f(w/v) * adicOrd x w`.
* `rightTranslate_quadNormIdele_eq_char_of_mem_cuspFormsChar`: on `CuspFormsChar k 𝔫 χ`,
  `rightTranslate (scalarGL (quadNormIdele (primeToIdele 𝔫₀ 𝔞)))` acts by
  `quadExtChar F d 𝔫 χ (rayClassMk 𝔪₀ 𝔞)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_places_above {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (v : New.FinPlace F) :
    {w : New.FinPlace (quadExtField F d) | w.below F = v}.Finite := by
  obtain ⟨w₀, hw₀⟩ := New.FinPlace.comap_surjective (algebraMap F (quadExtField F d)) v
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w₀
  rw [h2] at hmul
  have hwb : w₀.below F = v := hw₀
  rw [hwb] at hmul
  exact Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega

lemma adicOrd_quadNormIdele_eq_sum {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : (New.𝔸f (quadExtField F d))ˣ) (v : New.FinPlace F) :
    adicOrd (quadNormIdele F d hσ x) v =
      ∑ w ∈ (finite_places_above F h2 v).toFinset,
        (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * adicOrd x w := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F (quadExtField F d)) v
  have hwb : w.below F = v := hw
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [hwb, h2] at hmul
  have hfin := finite_places_above F h2 v
  have hS_pos : 0 < {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard := by
    by_contra! h0
    have h0' : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 0 := by omega
    rw [h0', zero_mul] at hmul; omega
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := by
    by_contra! h0
    have h0' : w.asIdeal.ramificationIdx (𝓞 F) = 0 := by omega
    rw [h0', zero_mul, mul_zero] at hmul; omega
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have hv_log (u : New.FinPlace (quadExtField F d)) (hub : u.below F = v) :
      (u.asIdeal.ramificationIdx (𝓞 F) : ℤ) * adicOrd (quadNormIdele F d hσ x) v =
        adicOrd x u + adicOrd x (New.FinPlace.comap (quadExtGalAut F d).toRingHom u) := by
    subst hub
    have : u.asIdeal.LiesOver (u.below F).asIdeal := ⟨rfl⟩
    have hev := quadNormAdele_evalAt F hσ x.1 u
    have hpow : Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl
        (quadNormAdele F d hσ x.1 (u.below F))) =
        Valued.v (quadNormAdele F d hσ x.1 (u.below F)) ^ u.asIdeal.ramificationIdx (𝓞 F) := by
      obtain ⟨e, -, he_pow⟩ :=
        New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d)) (u := u.below F) (w := u) rfl
      obtain ⟨ϖ, hϖ⟩ := (u.below F).intValuation_exists_uniformizer
      have hϖ_val : (u.below F).valuation F (ϖ : F) = WithZero.exp (-1) := by
        rw [HeightOneSpectrum.valuation_of_algebraMap]; exact hϖ
      have he_eq : e = u.asIdeal.ramificationIdx (𝓞 F) := by
        have h1 := he_pow (algebraMap F (New.LocField (u.below F)) (ϖ : F))
        rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation, New.v_algebraMap_eq_valuation,
          ← HeightOneSpectrum.valuation_liesOver (quadExtField F d) (u.below F) u (ϖ : F),
          hϖ_val] at h1
        have hlog := congrArg WithZero.log h1
        simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, mul_neg, mul_one,
          neg_inj] at hlog
        exact_mod_cast hlog.symm
      rw [← he_eq]; exact he_pow _
    have hval_eq := congrArg Valued.v hev
    rw [hpow, map_mul, New.v_locMap_eq_of_surjective _ rfl (quadExtGalAut F d).surjective] at hval_eq
    have hlog := congrArg WithZero.log hval_eq
    have hnz2 : Valued.v ((x : New.𝔸f (quadExtField F d)) u) ≠ 0 :=
      valued_coe_units_apply_ne_zero x u
    have hnz3 : Valued.v ((x : New.𝔸f (quadExtField F d))
        (New.FinPlace.comap (quadExtGalAut F d).toRingHom u)) ≠ 0 :=
      valued_coe_units_apply_ne_zero x _
    rw [WithZero.log_pow, WithZero.log_mul hnz2 hnz3] at hlog
    change (u.asIdeal.ramificationIdx (𝓞 F) : ℤ) *
        (Valued.v (((quadNormIdele F d hσ x : (New.𝔸f F)ˣ) : New.𝔸f F) (u.below F))).log = _ at hlog
    simp only [adicOrd_def] at hlog ⊢
    linear_combination -hlog
  by_cases hσw : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w
  · have hS1 : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 1 := by
      have hgal (τ : quadExtField F d ≃ₐ[F] quadExtField F d) :
          τ = AlgEquiv.refl ∨ τ = quadExtGalAut F d := by
        let pb : PowerBasis F (quadExtField F d) :=
          IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
        have hgen : IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d) =
            quadExtSqrtMem F d := Subtype.ext rfl
        have hsq : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2 := by
          rw [← map_pow, show (quadExtSqrtMem F d) ^ 2 = algebraMap F (quadExtField F d) (d : F) from
            Subtype.ext (by simpa [quadExtSqrtMem] using Rational.realQuadSqrt_sq d), τ.commutes]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · left; exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [pb, hgen] using h))
        · right; exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [pb, hgen, hσ] using h))
      have h1 : ∀ u, u.below F = v → u = w := by
        intro u hub
        obtain ⟨τ, hτ⟩ := New.FinPlace.exists_gal_comap_eq (K := F) (L := quadExtField F d)
          (hwb.trans hub.symm)
        rcases hgal τ with rfl | rfl
        · exact hτ.symm.trans (HeightOneSpectrum.ext (Ideal.comap_id _))
        · exact hτ.symm.trans hσw
      have heq : {u : New.FinPlace (quadExtField F d) | u.below F = v} = {w} :=
        Set.ext fun u ↦ ⟨fun hu ↦ h1 u hu, fun hu ↦ hu ▸ hwb⟩
      rw [heq, Set.ncard_singleton]
    have hfin_eq : hfin.toFinset = {w} := by
      ext u; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨fun hu ↦ by
        obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp hS1
        have hw1 : w ∈ ({u | u.below F = v} : Set _) := hwb
        have hu1 : u ∈ ({u | u.below F = v} : Set _) := hu
        rw [hu₀] at hw1 hu1; exact hu1.trans hw1.symm, fun hu ↦ hu ▸ hwb⟩
    rw [hfin_eq, Finset.sum_singleton]
    have hlog := hv_log w hwb
    rw [hσw] at hlog
    rw [hS1, one_mul] at hmul
    have he_le : w.asIdeal.ramificationIdx (𝓞 F) ≤ 2 := by nlinarith
    have hcases : w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 2 ∨
        w.asIdeal.ramificationIdx (𝓞 F) = 2 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
      interval_cases he : w.asIdeal.ramificationIdx (𝓞 F)
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩
    rcases hcases with ⟨he1, hf2⟩ | ⟨he2, hf1⟩
    · rw [he1] at hlog; rw [hf2]; push_cast at hlog ⊢; omega
    · rw [he2] at hlog; rw [hf1]; push_cast at hlog ⊢; omega
  · let w₂ := New.FinPlace.comap (quadExtGalAut F d).toRingHom w
    have hw₂b : w₂.below F = v := by
      rw [← hwb]; ext a
      change RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
          (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) a) ∈ w.asIdeal ↔ _
      rw [show RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
          (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) a) =
        RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) a from
          Subtype.ext ((quadExtGalAut F d).commutes a)]; rfl
    have hsub : ({w, w₂} : Set (New.FinPlace (quadExtField F d))) ⊆ {u | u.below F = v} := by
      rintro u (rfl | rfl) <;> assumption
    have hge2 : 2 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard :=
      (Set.ncard_pair (Ne.symm hσw)) ▸ Set.ncard_le_ncard hsub hfin
    have hef1 : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
    have he1 : w.asIdeal.ramificationIdx (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_right hef1
    have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left hef1
    have hS2 : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 2 := by nlinarith
    have hset_eq : ({w, w₂} : Set (New.FinPlace (quadExtField F d))) = {u | u.below F = v} :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair (Ne.symm hσw), hS2]) hfin
    have hfin_eq : hfin.toFinset = {w, w₂} := by
      ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      rw [← hset_eq]; simp
    have hf₂1 : w₂.asIdeal.inertiaDeg (𝓞 F) = 1 := by
      have hmul2 := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w₂
      rw [hw₂b, h2, hS2] at hmul2
      have hp2 : 0 < w₂.asIdeal.ramificationIdx (𝓞 F) * w₂.asIdeal.inertiaDeg (𝓞 F) :=
        Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul2; omega
      have hef2 : w₂.asIdeal.ramificationIdx (𝓞 F) * w₂.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
      exact Nat.eq_one_of_mul_eq_one_left hef2
    rw [hfin_eq, Finset.sum_pair (Ne.symm hσw), hf1, hf₂1]
    have hlog := hv_log w hwb
    rw [he1] at hlog; push_cast at hlog ⊢; omega

theorem rightTranslate_quadNormIdele_eq_char_of_mem_cuspFormsChar [NumberField.IsTotallyReal F]
    {d : ℕ} (hd : d.Prime) [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (𝔞 : idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫))) :
    rightTranslate (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) 𝔞))) f =
      (quadExtChar F d 𝔫 χ (rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) 𝔞) : ℂ) • f := by
  let F₀ := quadExtField F d; let 𝔪₀ := narrowRayModulus (quadExtLevel F d 𝔫)
  let 𝔪 := narrowRayModulus 𝔫
  let y := quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) 𝔞)
  have hy_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (y : New.𝔸f F) v = 1 :=
    fun v hv ↦ quadNormIdele_apply_eq_one_of_dvd F hσ
      (fun w hw ↦ primeToIdele_apply_eq_one (quadExtLevel F d 𝔫) 𝔞 hw) hv
  have hy_mem : toFractionalIdeal y ∈ TauCeti.NumberFieldArithmetic.idealsAway F 𝔪.support := by
    rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro v hv
    rw [count_coe_toFractionalIdeal, adicOrd_def,
      hy_one v ((Modulus.mem_support_iff 𝔪 v).mp hv), map_one, WithZero.log_one, neg_zero]
  let 𝔟 : idealsPrimeTo 𝔪 := ⟨toFractionalIdeal y, hy_mem⟩
  have hdiam := diamond_eq_rightTranslate_scalarGL 𝔟 rfl hy_one (CuspFormsChar_le_CuspForms k 𝔫 χ hf).1
  have hfa := (Submodule.mem_iInf _).mp hf.1.2 𝔟
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfa
  rw [hdiam, hfa]
  congr 1; apply congrArg (fun u : ℂˣ ↦ (u : ℂ)); apply congrArg χ
  let normHom : idealsPrimeTo 𝔪₀ →* idealsPrimeTo 𝔪 :=
    { toFun := fun I ↦ ⟨∏ᶠ w : New.FinPlace F₀,
          (w.below F).unitOfPrime F ^
            ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1), by
        rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro v hv
        have hfin_supp : ∀ᶠ w in Filter.cofinite,
            (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1 = 0 :=
          Filter.eventually_cofinite.mpr
            ((FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 F₀)⁰ F₀)).subset
              fun w hw h0 ↦ hw (by rw [show FractionalIdeal.count F₀ w I.1 = 0 from h0, mul_zero]))
        have hsup : (Function.mulSupport fun w : New.FinPlace F₀ ↦
            (w.below F).unitOfPrime F ^
              ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1)).Finite :=
          (Filter.eventually_cofinite.mp hfin_supp).subset fun w hw h0 ↦
            hw (by dsimp only at hw ⊢; rw [h0, zpow_zero])
        have hcoe : ((∏ᶠ w : New.FinPlace F₀, (w.below F).unitOfPrime F ^
              ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1) :
              (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
            ∏ᶠ w : New.FinPlace F₀, ((w.below F).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
              ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1) := by
          change Units.coeHom (FractionalIdeal (𝓞 F)⁰ F) _ = _
          rw [MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 F)⁰ F)) hsup]
          exact finprod_congr fun w ↦ by simp [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
        rw [hcoe]
        have hsup' : (Function.mulSupport fun w : New.FinPlace F₀ ↦
            ((w.below F).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
              ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1)).Finite :=
          (Filter.eventually_cofinite.mp hfin_supp).subset fun w hw h0 ↦
            hw (by dsimp only at hw ⊢; rw [h0, zpow_zero])
        rw [finprod_eq_prod _ hsup']
        have hprod_cnt : ∀ s : Finset (New.FinPlace F₀),
            (∀ w ∈ s, w.below F ≠ v ∨
              ((w.below F).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
                ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1) = 1) →
            FractionalIdeal.count F v (∏ w ∈ s, ((w.below F).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
              ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w I.1)) = 0 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp [FractionalIdeal.count_one]
          | @insert w s hws ih =>
            rw [Finset.prod_insert hws, FractionalIdeal.count_mul F v
              (zpow_ne_zero _ (by simpa using (w.below F).ne_bot))
              (Finset.prod_ne_zero_iff.mpr fun u _ ↦ zpow_ne_zero _ (by simpa using (u.below F).ne_bot)),
              ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu), add_zero]
            rcases hs w (Finset.mem_insert_self w s) with hne | h1'
            · rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal_coprime F v hne, mul_zero]
            · rw [h1', FractionalIdeal.count_one]
        refine hprod_cnt _ fun w _ ↦ ?_
        by_cases hwb : w.below F = v
        · right
          have hle : 𝔫.1 ≤ (w.below F).asIdeal :=
            hwb.symm ▸ Ideal.dvd_iff_le.mp ((Modulus.mem_support_iff 𝔪 v).mp hv)
          have hwdvd : w.asIdeal ∣ (quadExtLevel F d 𝔫).1 :=
            Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr hle)
          have hc0 := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp I.2 w
            ((Modulus.mem_support_iff 𝔪₀ w).mpr hwdvd)
          rw [hc0, mul_zero, zpow_zero]
        · left; exact hwb⟩
      map_one' := Subtype.ext (by simp [FractionalIdeal.count_one])
      map_mul' := fun I J ↦ Subtype.ext (by
        have hfin (L : idealsPrimeTo 𝔪₀) : (Function.mulSupport fun w : New.FinPlace F₀ ↦
            (w.below F).unitOfPrime F ^
              ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w L.1)).Finite :=
          (FractionalIdeal.finite_factors (L.1 : FractionalIdeal (𝓞 F₀)⁰ F₀)).subset fun w hw h0 ↦
            hw (by dsimp only at hw ⊢; rw [show FractionalIdeal.count F₀ w L.1 = 0 from h0, mul_zero, zpow_zero])
        simp only [Subgroup.coe_mul, Units.val_mul,
          FractionalIdeal.count_mul F₀ _ (Units.ne_zero I.1) (Units.ne_zero J.1), mul_add, zpow_add]
        exact finprod_mul_distrib (hfin I) (hfin J)) }
  have h𝔟_eq : 𝔟 = normHom 𝔞 := by
    apply Subtype.ext; apply Units.ext
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F (Units.ne_zero 𝔟.1),
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F (Units.ne_zero (normHom 𝔞).1)]
    refine finprod_congr fun v ↦ congrArg ((v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ ·) ?_
    change FractionalIdeal.count F v (toFractionalIdeal y : FractionalIdeal (𝓞 F)⁰ F) = _
    rw [count_coe_toFractionalIdeal, adicOrd_quadNormIdele_eq_sum F h2 hσ]
    have hsup : (Function.mulSupport fun w : New.FinPlace F₀ ↦
        (w.below F).unitOfPrime F ^
          ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1)).Finite :=
      (FractionalIdeal.finite_factors (𝔞.1 : FractionalIdeal (𝓞 F₀)⁰ F₀)).subset fun w hw h0 ↦
        hw (by dsimp only at hw ⊢; rw [show FractionalIdeal.count F₀ w 𝔞.1 = 0 from h0, mul_zero, zpow_zero])
    have hcoe : ((normHom 𝔞).1 : FractionalIdeal (𝓞 F)⁰ F) =
        ∏ w ∈ hsup.toFinset, ((w.below F).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
          ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1) := by
      change Units.coeHom (FractionalIdeal (𝓞 F)⁰ F) (∏ᶠ w, _) = _
      rw [MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 F)⁰ F)) hsup,
        finprod_eq_prod_of_mulSupport_subset _ (s := hsup.toFinset) fun w hw ↦
          hsup.mem_toFinset.mpr fun h1 ↦ hw (by simp [h1])]
      exact Finset.prod_congr rfl fun w _ ↦ by
        simp [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
    rw [hcoe]
    have hcnt_prod (s : Finset (New.FinPlace F₀)) :
        FractionalIdeal.count F v (∏ w ∈ s, ((w.below F).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
            ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1)) =
          ∑ w ∈ s, if w.below F = v then
            (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1 else 0 := by
      induction s using Finset.induction_on with
      | empty => simp [FractionalIdeal.count_one]
      | @insert w s hws ih =>
        rw [Finset.prod_insert hws, Finset.sum_insert hws, FractionalIdeal.count_mul F v
          (zpow_ne_zero _ (by simpa using (w.below F).ne_bot))
          (Finset.prod_ne_zero_iff.mpr fun u _ ↦ zpow_ne_zero _ (by simpa using (u.below F).ne_bot)),
          ih, FractionalIdeal.count_zpow]
        by_cases hwb : w.below F = v
        · rw [hwb, FractionalIdeal.count_self, mul_one]; simp
        · rw [FractionalIdeal.count_maximal_coprime F v hwb, mul_zero]; simp [hwb]
    rw [hcnt_prod]
    have hord_eq (w : New.FinPlace F₀) :
        adicOrd (primeToIdele (quadExtLevel F d 𝔫) 𝔞) w = FractionalIdeal.count F₀ w 𝔞.1 := by
      rw [← count_coe_toFractionalIdeal, toFractionalIdeal_primeToIdele]
    simp_rw [hord_eq]
    have hsum_eq : ∑ w ∈ (finite_places_above F h2 v).toFinset,
          (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1 =
        ∑ w ∈ (finite_places_above F h2 v).toFinset ∪ hsup.toFinset,
          if w.below F = v then
            (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1 else 0 := by
      refine (Finset.sum_congr rfl fun w hw ↦ ?_).trans
        (Finset.sum_subset Finset.subset_union_left fun w _ hnw ↦ by
          have hne : w.below F ≠ v := fun h ↦ hnw ((finite_places_above F h2 v).mem_toFinset.mpr h)
          simp [hne])
      have hwb : w.below F = v := (finite_places_above F h2 v).mem_toFinset.mp hw
      simp [hwb]
    rw [hsum_eq]
    refine (Finset.sum_subset Finset.subset_union_right fun w _ hnw ↦ ?_).symm
    split_ifs
    · have h1 : (w.below F).unitOfPrime F ^
          ((w.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ w 𝔞.1) = 1 := by
        by_contra hne; exact hnw (hsup.mem_toFinset.mpr hne)
      have hc := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
        FractionalIdeal.count F (w.below F) (I : FractionalIdeal (𝓞 F)⁰ F)) h1
      simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
        FractionalIdeal.count_zpow, FractionalIdeal.count_self, mul_one, Units.val_one,
        FractionalIdeal.count_one] at hc
      exact hc
    · rfl
  rw [h𝔟_eq]
  have hhom : (rayClassMk 𝔪).comp normHom = (quadNormRayClassMap F d 𝔫).comp (rayClassMk 𝔪₀) := by
    refine TauCeti.NumberFieldArithmetic.idealsAway_hom_ext fun J w hw hJw ↦ ?_
    have hw_ndvd : ¬ w.asIdeal ∣ 𝔪₀.finitePart := fun h ↦ hw ((Modulus.mem_support_iff 𝔪₀ w).mpr h)
    have hw_mem : w.asIdeal ∈ integralIdealsPrimeTo 𝔪₀ := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      refine ⟨w.ne_bot, by by_contra hne; exact hw_ndvd (Ideal.dvd_iff_le.mpr
        (le_sup_right.trans (w.isMaximal.eq_of_le hne le_sup_left).ge))⟩
    have hN_mem := relNorm_prime_mem F 𝔫 w hw_ndvd
    have hJ_eq : rayClassMk 𝔪₀ J = idealClass 𝔪₀ ⟨w.asIdeal, hw_mem⟩ := by
      rw [idealClass_apply]; congr 1; apply Subtype.ext; apply Units.ext
      simpa [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom] using hJw
    have hN_eq : normHom J = TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support
        ⟨Ideal.relNorm (𝓞 F) w.asIdeal, hN_mem⟩ := by
      apply Subtype.ext; apply Units.ext
      have hc (u : New.FinPlace F₀) : FractionalIdeal.count F₀ u J.1 = if u = w then 1 else 0 := by
        rw [hJw]; by_cases hu : u = w
        · subst hu; simp [FractionalIdeal.count_self]
        · simp [hu, FractionalIdeal.count_maximal_coprime F₀ u (Ne.symm hu)]
      change ((∏ᶠ u : New.FinPlace F₀, (u.below F).unitOfPrime F ^
        ((u.asIdeal.inertiaDeg (𝓞 F) : ℤ) * FractionalIdeal.count F₀ u J.1) :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = _
      rw [finprod_eq_single _ w fun u hu ↦ by simp [hc u, hu], hc w,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime, zpow_natCast,
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
      change ((New.FinPlace.below F w).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
          w.asIdeal.inertiaDeg (𝓞 F) =
        ((Ideal.relNorm (𝓞 F) w.asIdeal : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
      have hrel : Ideal.relNorm (𝓞 F) w.asIdeal =
          (New.FinPlace.below F w).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) :=
        Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (New.FinPlace.below F w).asIdeal
      rw [hrel, FractionalIdeal.coeIdeal_pow]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hJ_eq, hN_eq, ← idealClass_apply,
      quadNormRayClassMap_idealClass F hd h2 𝔫 w.asIdeal hw_mem hN_mem]
  exact DFunLike.congr_fun hhom 𝔞

end Lib.HilbertGalois
