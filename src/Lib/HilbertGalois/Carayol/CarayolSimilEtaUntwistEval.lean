module

public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux

/-!
# Local Evaluation & Unramifiedness of `carayolEtaUntwistChar`

Proves:
1. `carayolEtaUntwistChar_unramified`: `η_E` is unramified at `wE` whenever `χ_base` is unramified
   at `star wE` and at every `w' ∈ carayolStarHalfPlaces p b`.
2. `carayolEtaUntwistChar_apply_uniformizer`: exact value
   `(((p ^ f : ℂ) ^ (-M_det)) * χ_base(c_id) * lam)⁻¹` on `New.locIdele wE (New.uniformizer wE)`.
3. `carayolEtaUntwistChar_local_props_at_ell`: crystalline `IsGoodAt`, exact `HasJumpsAt`, and
   `PolyKillsAt` at BOTH `w_{u₀}` (type `0` ⇒ jump `{0}`) and `star w_{u₀}` (type `d_star ≥ 0`)
   under the local weight hypothesis `hu_wt`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section EtaLocalEval

variable {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]

private lemma star_below_K_ne {b : ℤ}
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {wE : New.FinPlace (cmCompositum F d)}
    (hwE_β : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal) :
    letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
    star (wE.below (New.QuadField d)) ≠ wE.below (New.QuadField d) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let K := New.QuadField d; let E := cmCompositum F d
  let jO : 𝓞 K →+* 𝓞 E := RingOfIntegers.mapRingHom (algebraMap K E)
  have hβK : jO (New.QuadField.betaK d) = carayolHalfInt F d := by
    apply Subtype.ext
    change quadFieldToCompositum F d ((1 + New.QuadField.sqrtNegD d) / 2) = (1 + sqrtNegDGen F d) / 2
    rw [map_div₀, map_add, map_one, map_ofNat, quadFieldToCompositum_sqrtNegD]
  have hst_O (x : 𝓞 K) : jO (star x) = star (jO x) :=
    Subtype.ext (quadFieldToCompositum_star (F := F) (d := d) x.val).symm
  intro heq
  have hβ_K : New.QuadField.betaK d - (b : 𝓞 K) ∈ (wE.below K).asIdeal := by
    rw [New.FinPlace.mem_comap]; change jO (New.QuadField.betaK d - (b : 𝓞 K)) ∈ wE.asIdeal
    rw [map_sub, hβK, map_intCast]; exact hwE_β
  have hst_K : star (New.QuadField.betaK d) - (b : 𝓞 K) ∈ (wE.below K).asIdeal := by
    rw [← heq, New.mem_star_place, star_sub, star_star, star_intCast]; exact hβ_K
  obtain ⟨u₁, u₂, hu⟩ := hcop
  have h1 : (1 : 𝓞 E) ∈ wE.asIdeal := by
    rw [← hu]
    refine wE.asIdeal.add_mem (wE.asIdeal.mul_mem_left _ hwE_β) (wE.asIdeal.mul_mem_left _ ?_)
    have h2 : jO (star (New.QuadField.betaK d) - (b : 𝓞 K)) ∈ wE.asIdeal :=
      (New.FinPlace.mem_comap (algebraMap K E) (w := wE) (x := star (New.QuadField.betaK d) - b)).mp hst_K
    rwa [map_sub, hst_O, hβK, map_intCast] at h2
  exact wE.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma carayolRestrictToQuadField_unramified (χ_base : New.AlgHeckeChar (cmCompositum F d))
    {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {wE : New.FinPlace (cmCompositum F d)} (hwE_p : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hwE_β : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hχ_sheet : ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b, New.CharUnramifiedAt χ_base.val.1 w') :
    letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
    New.CharUnramifiedAt (carayolRestrictToQuadField χ_base).val.1 (star (wE.below (New.QuadField d))) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let K := New.QuadField d; let E := cmCompositum F d
  let S := (carayolStarHalfPlaces_finite (F := F) (d := d) hp b).toFinset
  intro u hu
  have hprod : Units.map (New.finAdeleIncl K E).toMonoidHom (New.locIdele (star (wE.below K)) u) =
      ∏ w' ∈ S.attach, New.locIdele w'.1 (Units.map (New.locMap (algebraMap K E)
        ((starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β w'.1).mp
          ((carayolStarHalfPlaces_finite hp b).mem_toFinset.mp w'.2))).toMonoidHom u) := by
    apply Units.ext; ext1 w'
    change New.finAdeleIncl K E (New.locIdele (star (wE.below K)) u).val w' = _
    have hR : (∏ x ∈ S.attach, New.locIdele x.1 (Units.map (New.locMap (algebraMap K E)
        ((starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β x.1).mp
          ((carayolStarHalfPlaces_finite hp b).mem_toFinset.mp x.2))).toMonoidHom u)).val w' =
        ∏ x ∈ S.attach, (New.locIdele x.1 (Units.map (New.locMap (algebraMap K E)
          ((starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β x.1).mp
            ((carayolStarHalfPlaces_finite hp b).mem_toFinset.mp x.2))).toMonoidHom u)).val w' := by
      change (New.evalAt w') _ = _; rw [← Units.coeHom_apply, map_prod, map_prod]; rfl
    rw [hR]
    by_cases hw' : w' ∈ S
    · have hbel : New.FinPlace.below K (w' : New.FinPlace E) = star (wE.below K) :=
        (starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β w').mp
          ((carayolStarHalfPlaces_finite hp b).mem_toFinset.mp hw')
      rw [Finset.prod_eq_single ⟨w', hw'⟩
        (fun x _ hne ↦ New.locIdele_apply_of_ne (fun h ↦ hne (Subtype.ext h.symm)) _)
        (fun h ↦ absurd (Finset.mem_attach _ _) h), New.locIdele_apply_self,
        New.adeleMap_apply (algebraMap K E) hbel, New.locIdele_apply_self]
      rfl
    · have hbel : New.FinPlace.below K (w' : New.FinPlace E) ≠ star (wE.below K) := fun heq ↦ hw' <|
        (carayolStarHalfPlaces_finite hp b).mem_toFinset.mpr
          ((starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β w').mpr heq)
      rw [New.adeleMap_apply (algebraMap K E) rfl, New.locIdele_apply_of_ne hbel, map_one]
      exact (Finset.prod_eq_one fun x _ ↦ New.locIdele_apply_of_ne (fun h ↦ hw' (by rw [h]; exact x.2)) _).symm
  change χ_base.val.1 (Units.map (New.finAdeleIncl K E).toMonoidHom (New.locIdele (star (wE.below K)) u)) = 1
  rw [hprod, map_prod]
  refine Finset.prod_eq_one fun x _ ↦ hχ_sheet x.1
    ((carayolStarHalfPlaces_finite hp b).mem_toFinset.mp x.2) _ ?_
  obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap K E)
    ((starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β x.1).mp
      ((carayolStarHalfPlaces_finite hp b).mem_toFinset.mp x.2))
  change Valued.v (New.locMap (algebraMap K E) _ u.val) = 1
  rw [hr, hu, one_pow]

/-- `carayolEtaUntwistChar` is unramified at `wE` whenever `χ_base` is unramified at `star wE`
and on `carayolStarHalfPlaces p b`. -/
theorem carayolEtaUntwistChar_unramified (χ_base : New.AlgHeckeChar (cmCompositum F d)) (M_det : ℤ)
    {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {wE : New.FinPlace (cmCompositum F d)} (hwE_p : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hwE_β : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hχ_st : New.CharUnramifiedAt χ_base.val.1 (star wE))
    (hχ_sheet : ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b, New.CharUnramifiedAt χ_base.val.1 w') :
    New.CharUnramifiedAt (carayolEtaUntwistChar χ_base M_det).val.1 wE := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let K := New.QuadField d; let E := cmCompositum F d
  have h1 : New.CharUnramifiedAt (cmStarAlgHeckeChar χ_base).val.1 wE :=
    cmStarAlgHeckeChar_unramified χ_base hχ_st
  have hK_unr : New.CharUnramifiedAt (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base)).val.1 (wE.below K) :=
    cmStarAlgHeckeChar_unramified _ (carayolRestrictToQuadField_unramified χ_base hp hdvd hcop hwE_p hwE_β hχ_sheet)
  have h2 : New.CharUnramifiedAt (New.AlgHeckeChar.baseChange (K₀ := K) (E := E)
      (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base))).val.1 wE := fun u hu ↦ by
    change (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base)).val.1
      (Units.map (New.adeleNorm K E) (New.locIdele wE u)) = 1
    rw [New.adeleNorm_locIdele]
    refine hK_unr _ <|
      (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (wE.below K))).injective
        (NNReal.eq ?_)
    have h1 := New.norm_localNorm (K := K) (w := wE) u
    simpa [NumberField.FinitePlace.norm_def, hu] using h1
  have h3 : New.CharUnramifiedAt (carayolNormPowChar E 1).val.1 wE := fun u hu ↦ Units.ext <| by
    change ((New.finIdeleAbs (New.locIdele wE u) : ℂ) ^ 1) = 1
    rw [show New.finIdeleAbs (New.locIdele wE u) = 1 from
      New.ideleAbs_finIdeleIncl_eq_one (New.locIdele_mem_idelesUnitOff hu)]; simp
  intro u hu
  change (cmStarAlgHeckeChar χ_base).val.1 (New.locIdele wE u) *
      ((New.AlgHeckeChar.baseChange (K₀ := K) (E := E)
        (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base))).val.1 (New.locIdele wE u))⁻¹ *
      ((carayolNormPowChar E 1).val.1 (New.locIdele wE u)) ^ (-M_det) = 1
  rw [h1 u hu, h2 u hu, h3 u hu]; simp

/-- Exact uniformizer evaluation of `carayolEtaUntwistChar` at `wE`:
`η_E(locIdele wE ϖ_{wE}) = (((p ^ f : ℂ) ^ (-M_det)) * χ_base(c_id) * lam)⁻¹`. -/
theorem carayolEtaUntwistChar_apply_uniformizer (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (M_det : ℤ) {p f : ℕ} (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {wE : New.FinPlace (cmCompositum F d)} (hwE_q : wE.q = p ^ f)
    (hwE_p : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hwE_β : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hχ_st : New.CharUnramifiedAt χ_base.val.1 (star wE))
    (hχ_sheet : ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b, New.CharUnramifiedAt χ_base.val.1 w') :
    let c_id := carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)
    let lam : ℂ := ((χ_base.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))))⁻¹ : ℂˣ)
    ((carayolEtaUntwistChar χ_base M_det).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) =
      ((((p ^ f : ℂ) ^ (-M_det)) * (χ_base.val.1 c_id : ℂ)) * lam)⁻¹ := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let K := New.QuadField d; let E := cmCompositum F d
  let c_id := carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)
  have h1 : (cmStarAlgHeckeChar χ_base).val.1 (New.locIdele wE (New.uniformizer wE)) =
      χ_base.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))) :=
    cmStarAlgHeckeChar_apply_uniformizer χ_base hχ_st
  have h3 : (((carayolNormPowChar E 1) ^ (-M_det)).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) =
      ((p ^ f : ℂ) ^ (-M_det))⁻¹ := by
    have hstep : (((carayolNormPowChar E 1) ^ (-M_det)).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) =
        (((carayolNormPowChar E 1).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) ^ (-M_det)) := by
      change ((((carayolNormPowChar E 1).val.1 (New.locIdele wE (New.uniformizer wE))) ^ (-M_det) : ℂˣ) : ℂ) = _
      simp
    rw [hstep]
    change (((New.finIdeleAbs (New.locIdele wE (New.uniformizer wE)) : ℂ) ^ (1 : ℤ)) ^ (-M_det)) = _
    rw [New.finIdeleAbs_locIdele, New.norm_locField_eq_q_zpow (New.uniformizer wE).ne_zero,
      New.v_uniformizer, hwE_q]; simp
  have h2 : (New.AlgHeckeChar.baseChange (K₀ := K) (E := E)
      (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base))).val.1
      (New.locIdele wE (New.uniformizer wE)) = χ_base.val.1 c_id := by
    have _ : Fact p.Prime := ⟨hp⟩
    have hp_K : (p : 𝓞 K) ∈ (wE.below K).asIdeal := by rw [New.FinPlace.mem_comap, map_natCast]; exact hwE_p
    have hst_ne : star (wE.below K) ≠ wE.below K := star_below_K_ne hcop hwE_β
    obtain ⟨J, hlist, hcase⟩ := New.QuadField.prime_inert_or_eq_mul (w := wE.below K) hp_K
    have hp_st : (p : 𝓞 K) ∈ (star (wE.below K)).asIdeal := New.mem_star_place.mpr (by simpa using hp_K)
    have hJ : star (wE.below K) = J := ((hlist _).mp hp_st).resolve_left hst_ne
    have ⟨hqK, _, hspan⟩ : (wE.below K).q = p ∧ J.q = p ∧
        Ideal.span {(p : 𝓞 K)} = (wE.below K).asIdeal * J.asIdeal :=
      hcase.resolve_left fun ⟨heq, _⟩ ↦ hst_ne (hJ.trans heq.symm)
    have hp_not_sq : (p : 𝓞 K) ∉ (wE.below K).asIdeal ^ 2 := fun hsq ↦ by
      have hdvd_sq : (wE.below K).asIdeal ^ 2 ∣ (wE.below K).asIdeal * J.asIdeal := by
        rw [← hspan]; exact Ideal.dvd_span_singleton.mpr hsq
      rw [sq] at hdvd_sq
      have hdvd_J : (wE.below K).asIdeal ∣ J.asIdeal :=
        (mul_dvd_mul_iff_left (wE.below K).ne_bot).mp hdvd_sq
      have heq_id : J.asIdeal = (wE.below K).asIdeal :=
        J.isMaximal.eq_of_le (wE.below K).isMaximal.ne_top (Ideal.le_of_dvd hdvd_J)
      exact hst_ne (hJ.trans (IsDedekindDomain.HeightOneSpectrum.ext heq_id))
    have hvp_K : Valued.v (p : New.LocField (wE.below K)) = WithZero.exp (-1 : ℤ) := by
      rw [show (p : New.LocField (wE.below K)) = algebraMap K _ ((p : 𝓞 K) : K) by simp,
        New.v_algebraMap_eq_intValuation]
      have hle : (wE.below K).intValuation (p : 𝓞 K) ≤ WithZero.exp (-1 : ℤ) := by
        simpa using ((wE.below K).intValuation_le_pow_iff_mem (p : 𝓞 K) 1).mpr (by simpa using hp_K)
      have hgt : WithZero.exp (-2 : ℤ) < (wE.below K).intValuation (p : 𝓞 K) := by
        simpa using lt_of_not_ge (((wE.below K).intValuation_le_pow_iff_mem (p : 𝓞 K) 2).not.mpr hp_not_sq)
      have hne0 : (wE.below K).intValuation (p : 𝓞 K) ≠ 0 := by
        intro h0; rw [h0] at hgt; exact not_lt_zero hgt
      obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hn] at hle hgt ⊢
      have hn1 : Multiplicative.toAdd n ≤ -1 := WithZero.exp_le_exp.mp hle
      have hn2 : -2 < Multiplicative.toAdd n := WithZero.exp_lt_exp.mp hgt
      have hneq : Multiplicative.toAdd n = -1 := by omega
      exact congrArg WithZero.exp hneq
    have hnorm_v : Valued.v (New.localNorm K wE (New.uniformizer wE)).val = WithZero.exp (-(f : ℤ)) := by
      have hv := New.v_localNorm (K := K) (w := wE) (f := f) (by rw [hwE_q, hqK]) (New.uniformizer wE)
      rw [New.v_uniformizer] at hv; simpa [← WithZero.exp_nsmul] using hv
    let pfU : (New.LocField (wE.below K))ˣ :=
      Units.mk0 ((p ^ f : ℕ) : New.LocField (wE.below K)) (Nat.cast_ne_zero.mpr (pow_ne_zero f hp.ne_zero))
    have hv_pf : Valued.v pfU.val = WithZero.exp (-(f : ℤ)) := by
      change Valued.v ((p ^ f : ℕ) : New.LocField (wE.below K)) = _
      rw [Nat.cast_pow, map_pow, hvp_K]; simp [← WithZero.exp_nsmul]
    let u₀ : (New.LocField (wE.below K))ˣ := New.localNorm K wE (New.uniformizer wE) * pfU⁻¹
    have hu₀ : Valued.v u₀.val = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hnorm_v, hv_pf,
        mul_inv_cancel₀ WithZero.exp_ne_zero]
    have hK_unr := cmStarAlgHeckeChar_unramified (carayolRestrictToQuadField χ_base)
      (carayolRestrictToQuadField_unramified χ_base hp hdvd hcop hwE_p hwE_β hχ_sheet)
    change (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base)).val.1
      (Units.map (New.adeleNorm K E) (New.locIdele wE (New.uniformizer wE))) = _
    rw [New.adeleNorm_locIdele, show New.localNorm K wE (New.uniformizer wE) = pfU * u₀ by
      simp [u₀, mul_comm], map_mul, map_mul, hK_unr u₀ hu₀, mul_one]
    have hst_pf : Units.map (starRingAut : New.𝔸f K ≃+* New.𝔸f K).toMonoidHom
        (New.locIdele (wE.below K) pfU) =
        New.locIdele (star (wE.below K))
          (Units.mk0 ((p ^ f : ℕ) : New.LocField (star (wE.below K)))
            (Nat.cast_ne_zero.mpr (pow_ne_zero f hp.ne_zero))) := by
      apply Units.ext; ext1 u_K
      change (star (New.locIdele (wE.below K) pfU).val) u_K = _
      rw [New.finAdele_star_apply]
      by_cases h : u_K = star (wE.below K)
      · subst h; rw [New.locIdele_apply_self]
        have hss : star (star (wE.below K)) = wE.below K := star_star _
        have hloc : (New.locIdele (wE.below K) pfU).val (star (star (wE.below K))) =
            ((p ^ f : ℕ) : New.LocField (star (star (wE.below K)))) := by
          rw [hss, New.locIdele_apply_self]; rfl
        rw [hloc, map_natCast]; rfl
      · rw [New.locIdele_apply_of_ne h]
        have hne : star u_K ≠ wE.below K := fun heq ↦ h (by rw [← heq, star_star])
        rw [New.locIdele_apply_of_ne hne, map_one]
    change χ_base.val.1 (Units.map (New.finAdeleIncl K E).toMonoidHom
      (Units.map (starRingAut : New.𝔸f K ≃+* New.𝔸f K).toMonoidHom (New.locIdele (wE.below K) pfU))) = _
    rw [hst_pf]; congr 1
    apply Units.ext; ext1 w'
    change New.finAdeleIncl K E _ w' = (carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)).val w'
    rw [carayolCentralIdele_apply]
    by_cases hw' : w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b
    · simp only [hw', ↓reduceIte]
      have hbel : New.FinPlace.below K (w' : New.FinPlace E) = star (wE.below K) :=
        (starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β w').mp hw'
      rw [New.adeleMap_apply (algebraMap K E) hbel, New.locIdele_apply_self]
      change New.locMap (algebraMap K E) hbel ((p ^ f : ℕ) : New.LocField (star (wE.below K))) = _
      rw [map_natCast]
    · simp only [hw', ↓reduceIte]
      have hbel : New.FinPlace.below K (w' : New.FinPlace E) ≠ star (wE.below K) := fun heq ↦ hw' <|
        (starHalfPlaces_iff_below_K hp hdvd hcop hwE_p hwE_β w').mpr heq
      rw [New.adeleMap_apply (algebraMap K E) rfl, New.locIdele_apply_of_ne hbel, map_one]
  have heta : ((carayolEtaUntwistChar χ_base M_det).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) =
      ((cmStarAlgHeckeChar χ_base).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) *
      (((New.AlgHeckeChar.baseChange (K₀ := K) (E := E)
        (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base))).val.1
        (New.locIdele wE (New.uniformizer wE)) : ℂ))⁻¹ *
      (((carayolNormPowChar E 1) ^ (-M_det)).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂ) := by
    unfold carayolEtaUntwistChar
    change ((((cmStarAlgHeckeChar χ_base).val.1 (New.locIdele wE (New.uniformizer wE)) *
      ((New.AlgHeckeChar.baseChange (K₀ := K) (E := E)
        (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base))).val.1
        (New.locIdele wE (New.uniformizer wE)))⁻¹ *
      ((carayolNormPowChar E 1) ^ (-M_det)).val.1 (New.locIdele wE (New.uniformizer wE)) : ℂˣ)) : ℂ) = _
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  rw [heta, h1, h2, h3]
  have hlam : ((χ_base.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))) : ℂˣ) : ℂ) =
      (((χ_base.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))))⁻¹ : ℂˣ) : ℂ)⁻¹ := by
    simp
  dsimp only
  rw [hlam, mul_inv, mul_inv]; ring

end EtaLocalEval

end Lib.HilbertGalois.Carayol
