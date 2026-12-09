module

public import Lib.HilbertGalois.Carayol.CarayolCentralUnits
public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
import Lib.ClassField.HeckeCharacter.Basic
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Mathlib.Algebra.Order.Star.Int

/-!
# Congruence Neatness of `gPrimeGammaStab` (`G'(ℚ)⁺ ∩ g K g⁻¹`)

Proves `gPrimeGammaStab_eq_quatOne`: under `CarayolGPrimeNeatLevel`, every `γ ∈ gPrimeGammaStab K g`
lies in `ι_D(D¹(ℚ)⁺)`, satisfies `q_g⁻¹ * D.diagEmb d₀ * q_g ∈ D.adelicOrderUnits 𝒪`, and has
trivial center.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma quatNrd_one_add_zsmul' {R : Type*} [CommRing R] {a b : R} (m : ℤ) (y : ℍ[R, a, b]) :
    quatNrd (1 + m • y) = 1 + (m : R) * quatTrd y + (m : R) ^ 2 * quatNrd y := by
  rcases y with ⟨_, _, _, _⟩; simp [quatNrd, quatTrd, zsmul_eq_mul]; ring

private lemma exists_finPlace_above_pneat (E : Type) [Field E] [NumberField E]
    {p_neat : ℕ} (hp_prime : p_neat.Prime) :
    ∃ w : New.FinPlace E, (p_neat : 𝓞 E) ∈ w.asIdeal ∧
      Ideal.comap (algebraMap ℤ (𝓞 E)) w.asIdeal = Ideal.span {(p_neat : ℤ)} := by
  have hI : Ideal.span {(p_neat : 𝓞 E)} ≠ ⊤ := fun htop ↦ by
    have h1 := Ideal.absNorm_eq_one_iff.mpr htop
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank E,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (one_lt_pow₀ hp_prime.one_lt Module.finrank_pos.ne').ne' h1
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hI
  have hM_ne : M ≠ ⊥ := fun hbot ↦
    hp_prime.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hM_le (Ideal.subset_span rfl))))
  let w : New.FinPlace E := ⟨M, hM_max.isPrime, hM_ne⟩
  have hpw : (p_neat : 𝓞 E) ∈ w.asIdeal := hM_le (Ideal.subset_span rfl)
  have hmaxZ : (Ideal.span {(p_neat : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp_prime).irreducible
  have hcom_eq : Ideal.comap (algebraMap ℤ (𝓞 E)) w.asIdeal = Ideal.span {(p_neat : ℤ)} :=
    (hmaxZ.eq_of_le (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 E))).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using hpw)))).symm
  exact ⟨w, hpw, hcom_eq⟩

private lemma stab_zeta_eq_one {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {k : carayolSimilAdelic D d} (hk : k ∈ K)
    (hfac : ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (q : D.QuatAdelic),
      e ∈ New.idelesUnitOff ∅ ∧ q ∈ D.adelicOrderUnits 𝒪 ∧
      k.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
        carayolQuatInclAdelic D (cmCompositum F d) q)
    (e : (cmCompositum F d)ˣ)
    (hk_nrd : quatNrd k.val.val =
      (New.principalIdele (⟨e.val * (star e.val)⁻¹, star e.val * e.val⁻¹,
        by simp [mul_assoc], by simp [mul_assoc]⟩ : (cmCompositum F d)ˣ)).val) :
    star e.val = e.val := by
  let E := cmCompositum F d
  let ζ : Eˣ := ⟨e.val * (star e.val)⁻¹, star e.val * e.val⁻¹,
    by simp [mul_assoc], by simp [mul_assoc]⟩
  have hζ_int : IsIntegral ℤ ζ.val := by
    have h_prin : algebraMap E (New.𝔸f E) ζ.val = (New.principalIdele ζ).val := rfl
    exact New.algebraMap_mem_Ô.mp (by rw [h_prin, ← hk_nrd]; exact quatNrd_mem_Ô_of_fac 𝒪 hfac)
  have hζ_unitary : ζ.val ∈ unitary E := by
    have hst : star ζ.val = ζ⁻¹.val := by
      change star (e.val * (star e.val)⁻¹) = star e.val * e.val⁻¹
      rw [star_mul, star_inv₀, star_star, mul_comm]
    exact ⟨by rw [hst, ← Units.val_mul, inv_mul_cancel, Units.val_one],
      by rw [hst, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  have hζ_pow : ζ.val ^ NumberField.Units.torsionOrder E = 1 :=
    New.pow_torsionOrder_eq_one ⟨ζ.val, hζ_unitary⟩ hζ_int
  have hζ_one : ζ.val = 1 := by
    by_contra hne
    let m : ℕ := NumberField.Units.torsionOrder E
    obtain ⟨w, hpw, hcom_eq⟩ := exists_finPlace_above_pneat E hNeat.hp_prime
    have hm_not : (m : 𝓞 E) ∉ w.asIdeal := fun hm_mem ↦ by
      have hcom : ((m : ℤ) : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 E)) w.asIdeal := by simpa using hm_mem
      rw [hcom_eq, Ideal.mem_span_singleton] at hcom
      exact hNeat.hp_tor (Int.natCast_dvd_natCast.mp hcom)
    let ζ_O : 𝓞 E := ⟨ζ.val, hζ_int⟩
    have hmem_p : ∃ t : 𝓞 E, ζ_O - 1 = (hNeat.p_neat : 𝓞 E) * t := by
      have ht_Ô : algebraMap E (New.𝔸f E) ((ζ.val - 1) / (hNeat.p_neat : E)) ∈ New.Ô E :=
        New.mem_Ô.mpr fun w' ↦ New.mem_LocInt.mpr <| by
          have hcomp : algebraMap E (New.𝔸f E) ((ζ.val - 1) / (hNeat.p_neat : E)) w' =
              (quatNrd k.val.val w' - 1) / (hNeat.p_neat : New.LocField w') := by
            have h1 : quatNrd k.val.val w' = (New.principalIdele ζ).val w' := congrFun (congrArg DFunLike.coe hk_nrd) w'
            rw [h1]
            change algebraMap E (New.LocField w') ((ζ.val - 1) / (hNeat.p_neat : E)) =
              (algebraMap E (New.LocField w') ζ.val - 1) / (hNeat.p_neat : New.LocField w')
            rw [map_div₀, map_sub, map_one, map_natCast]
          rw [hcomp]
          by_cases hpw' : (hNeat.p_neat : 𝓞 E) ∈ w'.asIdeal
          · exact New.mem_LocInt.mp (hNeat.hK_congr_p k hk w' hpw').2
          · have hv_num : Valued.v (quatNrd k.val.val w' - 1) ≤ 1 := by
              have h1 : quatNrd k.val.val w' = algebraMap E (New.LocField w') (ζ_O - 1 : 𝓞 E).1 + 1 := by
                have h2 : quatNrd k.val.val w' = (New.principalIdele ζ).val w' :=
                  congrFun (congrArg DFunLike.coe hk_nrd) w'
                rw [h2]; change algebraMap E (New.LocField w') ζ.val = algebraMap E (New.LocField w') (ζ.val - 1) + 1
                rw [map_sub, map_one]; ring
              rw [h1, add_sub_cancel_right]
              exact New.mem_Ô.mp (New.coe_mem_Ô (ζ_O - 1)) w'
            have hv_p : Valued.v (hNeat.p_neat : New.LocField w') = 1 := by
              rw [show (hNeat.p_neat : New.LocField w') = algebraMap E (New.LocField w') ((hNeat.p_neat : 𝓞 E) : E) by simp,
                New.v_algebraMap_eq_intValuation]
              exact (w'.intValuation_eq_one_iff.mpr hpw')
            rw [div_eq_mul_inv, map_mul, map_inv₀, hv_p, inv_one, mul_one]; exact hv_num
      refine ⟨⟨(ζ.val - 1) / (hNeat.p_neat : E), New.algebraMap_mem_Ô.mp ht_Ô⟩, Subtype.ext ?_⟩
      change ζ.val - 1 = (hNeat.p_neat : E) * ((ζ.val - 1) / (hNeat.p_neat : E))
      field_simp [Nat.cast_ne_zero.mpr hNeat.hp_prime.ne_zero]
    obtain ⟨t, ht⟩ := hmem_p
    have hmem_w : ζ_O - 1 ∈ w.asIdeal := ht ▸ w.asIdeal.mul_mem_right t hpw
    have hsum0 : ∑ i ∈ Finset.range m, ζ_O ^ i = 0 :=
      (mul_eq_zero.mp (by rw [geom_sum_mul, show ζ_O ^ m = 1 from Subtype.ext hζ_pow, sub_self])).resolve_right
        (sub_ne_zero.mpr fun h ↦ hne (congrArg Subtype.val h))
    exact hm_not <| (show (m : 𝓞 E) = ∑ i ∈ Finset.range m, (1 - ζ_O ^ i) by
        simp [Finset.sum_sub_distrib, hsum0]) ▸ w.asIdeal.sum_mem fun i _ ↦ by
      rw [show (1 - ζ_O ^ i : 𝓞 E) = -(ζ_O - 1) * ∑ j ∈ Finset.range i, ζ_O ^ j by
        rw [neg_mul, mul_comm (ζ_O - 1), geom_sum_mul]; ring]
      exact w.asIdeal.mul_mem_right _ (w.asIdeal.neg_mem hmem_w)
  have := congrArg (· * star e.val) hζ_one
  simpa [ζ, mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr e.ne_zero)] using this.symm

private lemma stab_nrd_eq {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {g : carayolSimilAdelic D d} {γ : carayolSimilRatPos D d}
    {d₀ : D.Carrierˣ} {e : (cmCompositum F d)ˣ}
    (hγ_eq : γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val)
    (hnorm_one : algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e.val * star e.val) = 1) :
    quatNrd (g⁻¹ * carayolSimilRatPosToAdelic γ * g).val.val =
      (New.principalIdele (⟨e.val * (star e.val)⁻¹, star e.val * e.val⁻¹,
        by simp [mul_assoc], by simp [mul_assoc]⟩ : (cmCompositum F d)ˣ)).val := by
  let ζ : (cmCompositum F d)ˣ := ⟨e.val * (star e.val)⁻¹, star e.val * e.val⁻¹,
    by simp [mul_assoc], by simp [mul_assoc]⟩
  have hn_k : quatNrd (g⁻¹ * carayolSimilRatPosToAdelic γ * g).val.val =
      quatNrd (carayolSimilRatPosToAdelic γ).val.val := by
    change quatNrd (g.val⁻¹.val * (carayolSimilRatPosToAdelic γ).val.val * g.val.val) = _
    rw [map_mul, map_mul, mul_right_comm _ (quatNrd _), ← map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  rw [hn_k]
  have hq_diag_eq : (carayolQuatInclAdelic D (cmCompositum F d) (D.diagEmb d₀)).val =
      quatMap ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
        (algebraMap F (cmCompositum F d))) d₀.val := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      exact New.adeleMap_algebraMap (algebraMap F (cmCompositum F d)) _
  have hγ_fac : (carayolSimilRatPosToAdelic γ).val.val =
      carayolCMInclAdelic D (cmCompositum F d) (New.principalIdele e).val *
        (carayolQuatInclAdelic D (cmCompositum F d) (D.diagEmb d₀)).val := by
    have hcar : (carayolSimilRatPosToAdelic γ).val.val =
        quatMap (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))) γ.1.val := rfl
    rw [hcar, hγ_eq, hq_diag_eq]
    exact (quatMap_smul_eq' (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))) rfl rfl e.val
      (quatMap (algebraMap F (cmCompositum F d)) d₀.val)).symm
  rw [hγ_fac, map_mul]
  have h1 : quatNrd (carayolCMInclAdelic D (cmCompositum F d) (New.principalIdele e).val) =
      (New.principalIdele e).val * (New.principalIdele e).val := by
    change quatNrd (⟨(New.principalIdele e).val, 0, 0, 0⟩ : carayolAdelicAlg D (cmCompositum F d)) = _
    rw [quatNrd_mk']; ring
  have h2 : quatNrd (carayolQuatInclAdelic D (cmCompositum F d) (D.diagEmb d₀)).val =
      algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
        (algebraMap F (cmCompositum F d) (D.nrd d₀.val)) := by
    rw [hq_diag_eq, show D.nrd d₀.val = quatNrd d₀.val from rfl]
    rcases d₀.val with ⟨r, i, j, l⟩
    exact quatNrd_quatMap'
      ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d)))
      rfl rfl r i j l
  rw [h1, h2]
  have hζ_eq : ζ.val = e.val * e.val * algebraMap F (cmCompositum F d) (D.nrd d₀.val) := by
    calc e.val * (star e.val)⁻¹
        = e.val * (star e.val)⁻¹ *
            (algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e.val * star e.val)) := by
          rw [hnorm_one, mul_one]
      _ = e.val * e.val * algebraMap F (cmCompositum F d) (D.nrd d₀.val) *
            (star e.val * (star e.val)⁻¹) := by ring
      _ = e.val * e.val * algebraMap F (cmCompositum F d) (D.nrd d₀.val) := by
          rw [mul_inv_cancel₀ (star_ne_zero.mpr e.ne_zero), mul_one]
  change _ = algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) ζ.val
  rw [hζ_eq, map_mul, map_mul]; rfl

private lemma stab_center_ne_neg_one {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {q_g : D.QuatAdelic} {k : carayolSimilAdelic D d} (hk : k ∈ K)
    {d₀' : D.Carrierˣ} (hd₀'_nrd : D.nrd d₀'.val = 1)
    (hk_quat : k.val = carayolQuatInclAdelic D (cmCompositum F d) (q_g⁻¹ * D.diagEmb d₀' * q_g))
    {u : Fˣ} (hu : d₀' = centralUnit D u) : u = 1 := by
  have hu_sq : u ^ 2 = 1 := by
    have := hd₀'_nrd; rw [hu, nrd_centralUnit] at this; exact Units.ext (by simpa [sq] using this)
  rcases mul_eq_zero.mp (by rw [show (u.val - 1) * (u.val + 1) = u.val ^ 2 - 1 by ring,
    show u.val ^ 2 = (u ^ 2).val from rfl, hu_sq, Units.val_one, sub_self]) with h1 | h2
  · exact Units.ext (sub_eq_zero.mp h1)
  · exfalso
    have hneg1 : k.val.val = (-1 : carayolAdelicAlg D (cmCompositum F d)) := by
      have hcu : q_g⁻¹ * D.diagEmb d₀' * q_g = D.diagEmb (centralUnit D (-1)) := by
        have hu_neg : u = -1 := Units.ext (add_eq_zero_iff_eq_neg.mp h2)
        rw [hu, hu_neg, centralUnit_comm]
      have hdiag : (D.diagEmb (centralUnit D (-1))).val = (-1 : D.AdelicRing) := by
        rw [show centralUnit D (-1) = (-1 : D.Carrierˣ) from
          Units.ext (QuaternionAlgebra.ext (by simp [centralUnit])
            (by simp [centralUnit]) (by simp [centralUnit]) (by simp [centralUnit]))]
        change quatMap (algebraMap F (New.𝔸f F)) ((-1 : D.Carrierˣ) : D.Carrier) = -1
        rw [Units.val_neg, Units.val_one, map_neg, map_one]
      rw [hk_quat, hcu]
      change carayolQuatInclRing D (cmCompositum F d) (D.diagEmb (centralUnit D (-1))).val = -1
      rw [hdiag, map_neg, map_one]
    obtain ⟨w, hpw, hcom_eq⟩ := exists_finPlace_above_pneat (cmCompositum F d) hNeat.hp_prime
    have h4_div : Valued.v ((-4 : New.LocField w) / (hNeat.p_neat : New.LocField w)) ≤ 1 := by
      have htr_neg : quatTrd k.val.val w = -2 := by
        rw [hneg1]; change (2 : New.LocField w) * (-1 : New.LocField w) = -2; norm_num
      have hc := New.mem_LocInt.mp (hNeat.hK_congr_p k hk w hpw).1
      rwa [htr_neg, show (-2 - 2 : New.LocField w) = -4 by norm_num] at hc
    have hp_lt : Valued.v (hNeat.p_neat : New.LocField w) < 1 := by
      rw [show (hNeat.p_neat : New.LocField w) =
          algebraMap (cmCompositum F d) (New.LocField w) ((hNeat.p_neat : 𝓞 (cmCompositum F d)) : cmCompositum F d) by simp,
        New.v_algebraMap_eq_intValuation]
      exact (w.intValuation_lt_one_iff_mem _).mpr hpw
    have hp_ne : (hNeat.p_neat : New.LocField w) ≠ 0 := by
      rw [show (hNeat.p_neat : New.LocField w) = algebraMap (cmCompositum F d) (New.LocField w) (hNeat.p_neat : cmCompositum F d) by simp]
      exact (algebraMap (cmCompositum F d) (New.LocField w)).injective.ne (Nat.cast_ne_zero.mpr hNeat.hp_prime.ne_zero)
    have hp_v : 0 < Valued.v (hNeat.p_neat : New.LocField w) := by
      rw [pos_iff_ne_zero]; intro h0; exact hp_ne ((Valuation.zero_iff _).mp h0)
    have h4_lt : Valued.v (4 : New.LocField w) < 1 := by
      rw [map_div₀, Valuation.map_neg, div_eq_mul_inv] at h4_div
      have h1 : Valued.v (4 : New.LocField w) =
          (Valued.v (4 : New.LocField w) * (Valued.v (hNeat.p_neat : New.LocField w))⁻¹) *
            Valued.v (hNeat.p_neat : New.LocField w) := by
        rw [mul_assoc, inv_mul_cancel₀ hp_v.ne', mul_one]
      rw [h1]
      exact mul_lt_of_le_one_of_lt h4_div hp_lt
    have h4_mem : (4 : 𝓞 (cmCompositum F d)) ∈ w.asIdeal := by
      rw [← w.intValuation_lt_one_iff_mem 4, ← New.v_algebraMap_eq_intValuation,
        show algebraMap (cmCompositum F d) (New.LocField w) ((4 : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
          (4 : New.LocField w) from map_ofNat _ 4]
      exact h4_lt
    have hdvd : (hNeat.p_neat : ℤ) ∣ 4 := by
      have hcom : ((4 : ℤ) : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 (cmCompositum F d))) w.asIdeal := by simpa using h4_mem
      rw [hcom_eq, Ideal.mem_span_singleton] at hcom; exact hcom
    have := hNeat.hp_5; have := Int.le_of_dvd (by norm_num) hdvd; omega

private lemma stab_hγ_scale {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {g : carayolSimilAdelic D d} {γ : carayolSimilRatPos D d}
    (hγ : γ ∈ gPrimeGammaStab D d K g) :
    γ.1.val * carayolStar γ.1.val = 1 := by
  let E := cmCompositum F d
  obtain ⟨q_γ, hqγ_pos, hqγ_star⟩ := γ.property
  have hγ_scale : carayolSimilScaleVal (carayolSimilRatPosToAdelic γ) = q_γ := by
    have h₁ := (carayolSimilRatPosToAdelic γ).property.choose_spec.choose_spec.2
    have h₂ : (carayolSimilRatPosToAdelic γ).val.val *
          carayolStarAdelic (carayolSimilRatPosToAdelic γ).val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((q_γ : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      change carayolDiagEmbE D E γ.1.val * carayolStarAdelic (carayolDiagEmbE D E γ.1.val) = _
      have hst : carayolStarAdelic (carayolDiagEmbE D E γ.1.val) = carayolDiagEmbE D E (carayolStar γ.1.val) := by
        rcases γ.1.val with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [carayolStarAdelic, carayolDiagEmbE, carayolStar, quatMap, New.star_algebraMap_finAdele]
      rw [hst, ← map_mul, hqγ_star]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) hqγ_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))
  have hqγ_one : q_γ = 1 := by
    have h := hNeat.hK_scale (g⁻¹ * carayolSimilRatPosToAdelic γ * g) hγ
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, carayolSimilScaleVal_inv, hγ_scale,
      mul_assoc, mul_comm q_γ, ← mul_assoc, inv_mul_cancel₀ (carayolSimilScaleVal_pos g).ne', one_mul] at h
    exact h
  simpa [hqγ_one] using hqγ_star

private lemma stab_norm_one {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {γ : carayolSimilRatPos D d} {d₀ : D.Carrierˣ} {e : (cmCompositum F d)ˣ}
    (hqγ_star : γ.1.val * carayolStar γ.1.val = 1)
    (hγ_eq : γ.1.val = e.val • quatMap (algebraMap F (cmCompositum F d)) d₀.val) :
    algebraMap F (cmCompositum F d) (D.nrd d₀.val) * (e.val * star e.val) = 1 := by
  let E := cmCompositum F d
  have hmul : γ.1.val * carayolStar γ.1.val =
      ⟨algebraMap F E (D.nrd d₀.val) * (e.val * star e.val), 0, 0, 0⟩ := by
    rw [hγ_eq]
    have hsm (c : E) (x : carayolAlg D E) : c • x = ⟨c, 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp [Algebra.smul_def]
    have hst_e : carayolStar (⟨e.val, 0, 0, 0⟩ : carayolAlg D E) = ⟨star e.val, 0, 0, 0⟩ := by
      ext <;> simp [carayolStar]
    have hst_ι : carayolStar (quatMap (algebraMap F E) d₀.val) = quatMap (algebraMap F E) (star d₀.val) := by
      have hsf (x : F) : star (algebraMap F E x) = algebraMap F E x := by
        simpa using cmCompositum_star_algebraMap F d x
      ext <;> simp [carayolStar, quatMap, hsf]
    rw [hsm, carayolStar_mul (cmCompositum_star_algebraMap F d D.a)
      (cmCompositum_star_algebraMap F d D.b), hst_e, mul_assoc,
      ← mul_assoc (quatMap (algebraMap F E) d₀.val), hst_ι, ← map_mul, QuaternionAlgebra.mul_star_eq_coe]
    have hnrd : quatMap (algebraMap F E) (algebraMap F D.Carrier (d₀.val * star d₀.val).re) =
        ⟨algebraMap F E (D.nrd d₀.val), 0, 0, 0⟩ := by
      change quatMap (algebraMap F E) (algebraMap F D.Carrier (D.nrd d₀.val)) = _; ext <;> simp [quatMap]
    change { re := e.val, imI := 0, imJ := 0, imK := 0 } *
        (quatMap (algebraMap F E) (algebraMap F D.Carrier (d₀.val * star d₀.val).re) *
          { re := star e.val, imI := 0, imJ := 0, imK := 0 }) = _
    rw [hnrd]; ext <;> simp [mul_comm, mul_assoc]
  exact (congrArg QuaternionAlgebra.re (hqγ_star.symm.trans hmul)).symm

private lemma stab_hk_quat {D : QuatAlg F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {g : carayolSimilAdelic D d} {e_g : (New.𝔸f (cmCompositum F d))ˣ} {q_g : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
      carayolQuatInclAdelic D (cmCompositum F d) q_g)
    {γ : carayolSimilRatPos D d} {d₀' : D.Carrierˣ}
    (hγ_d₀' : γ.1.val = quatMap (algebraMap F (cmCompositum F d)) d₀'.val) :
    (g⁻¹ * carayolSimilRatPosToAdelic γ * g).val =
      carayolQuatInclAdelic D (cmCompositum F d) (q_g⁻¹ * D.diagEmb d₀' * q_g) := by
  let E := cmCompositum F d
  have hg_inv : (g⁻¹).val = carayolQuatInclAdelic D E q_g⁻¹ *
      (Units.map (carayolCMInclAdelic D E).toMonoidHom e_g)⁻¹ := by
    apply Units.ext; change (g.val⁻¹).val = _; rw [hg, mul_inv_rev, ← map_inv, ← map_inv]
  have hγ_diag : (carayolSimilRatPosToAdelic γ).val = carayolQuatInclAdelic D E (D.diagEmb d₀') := by
    apply Units.ext
    have hcar : ((carayolSimilRatPosToAdelic γ).val : carayolAdelicAlg D E) =
        quatMap (algebraMap E (New.𝔸f E)) γ.1.val := rfl
    rw [hcar, hγ_d₀']
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> exact (New.adeleMap_algebraMap (algebraMap F E) _).symm
  change (g⁻¹).val * (carayolSimilRatPosToAdelic γ).val * g.val = _
  rw [hg_inv, hγ_diag, hg]
  let eU := Units.map (carayolCMInclAdelic D E).toMonoidHom e_g
  calc (carayolQuatInclAdelic D E q_g⁻¹ * eU⁻¹) * carayolQuatInclAdelic D E (D.diagEmb d₀') *
        (eU * carayolQuatInclAdelic D E q_g)
      = carayolQuatInclAdelic D E q_g⁻¹ * (eU⁻¹ * (carayolQuatInclAdelic D E (D.diagEmb d₀') * eU)) *
          carayolQuatInclAdelic D E q_g := by simp only [mul_assoc]
    _ = carayolQuatInclAdelic D E q_g⁻¹ * carayolQuatInclAdelic D E (D.diagEmb d₀') *
          carayolQuatInclAdelic D E q_g := by
        rw [cmIncl_comm_quatIncl, ← mul_assoc eU⁻¹, inv_mul_cancel, one_mul]
    _ = carayolQuatInclAdelic D E (q_g⁻¹ * D.diagEmb d₀' * q_g) := by
        simp only [(carayolQuatInclAdelic D E).map_mul]

/-- Under `CarayolGPrimeNeatLevel`, every `γ ∈ gPrimeGammaStab K g` is `ι_D d₀` with
`d₀ ∈ D.plusGroup τ₀`, `D.nrd d₀ = 1`, `q_g⁻¹ * D.diagEmb d₀ * q_g ∈ D.adelicOrderUnits 𝒪`,
and `γ` has trivial center. -/
theorem gPrimeGammaStab_eq_quatOne {D : QuatAlg F} (τ₀ : InfinitePlace F) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {g : carayolSimilAdelic D d} {e_g : (New.𝔸f (cmCompositum F d))ˣ} {q_g : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
      carayolQuatInclAdelic D (cmCompositum F d) q_g)
    {γ : carayolSimilRatPos D d} (hγ : γ ∈ gPrimeGammaStab D d K g) :
    ∃ d₀ : D.plusGroup τ₀, D.nrd d₀.1.val = 1 ∧
      γ.1.val = quatMap (algebraMap F (cmCompositum F d)) d₀.1.val ∧
      q_g⁻¹ * D.diagEmb d₀.1 * q_g ∈ D.adelicOrderUnits 𝒪 ∧
      (∀ u : Fˣ, d₀.1 = centralUnit D u → u = 1) := by
  classical
  let E := cmCompositum F d
  let k : carayolSimilAdelic D d := g⁻¹ * carayolSimilRatPosToAdelic γ * g
  have hfac_k := hNeat.hK_fac k hγ
  obtain ⟨d₀, e, hd₀_pos, hγ_eq⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
  have hnorm_one := stab_norm_one (stab_hγ_scale 𝒪 hNeat hγ) hγ_eq
  have hstar_e : star e.val = e.val :=
    stab_zeta_eq_one 𝒪 hNeat hγ hfac_k e (stab_nrd_eq hγ_eq hnorm_one)
  have he_F : algebraMap F E (cmRealPart d e.val) = e.val := by
    have hsp := (cmPart_spec d e.val).1; rw [hstar_e] at hsp; simpa [two_mul] using hsp
  let e₀ : Fˣ := Units.mk0 (cmRealPart d e.val) fun h0 ↦ e.ne_zero (by rw [← he_F, h0, map_zero])
  let d₀' : D.Carrierˣ := Units.map (algebraMap F D.Carrier).toMonoidHom e₀ * d₀
  have hd₀'_nrd : D.nrd d₀'.val = 1 := by
    have h1 : D.nrd d₀'.val = e₀.val ^ 2 * D.nrd d₀.val := by
      change D.nrd (algebraMap F D.Carrier e₀.val * d₀.val) = _
      rw [map_mul, show D.nrd (algebraMap F D.Carrier e₀.val) = e₀.val ^ 2 from by
        change quatNrd (algebraMap F D.Carrier e₀.val) = _; simp [quatNrd, sq]]
    have h2 : algebraMap F E (e₀.val ^ 2 * D.nrd d₀.val) = 1 := by
      rw [map_mul, map_pow, show algebraMap F E e₀.val = e.val from he_F, sq]
      rw [hstar_e] at hnorm_one
      simpa [mul_comm, mul_left_comm, mul_assoc] using hnorm_one
    exact (algebraMap F E).injective (by rw [h1, h2, map_one])
  have hd₀'_pos : d₀' ∈ D.plusGroup τ₀ := by
    show 0 < realEmb τ₀ (D.nrd d₀'.val); rw [hd₀'_nrd, map_one]; exact one_pos
  have hγ_d₀' : γ.1.val = quatMap (algebraMap F E) d₀'.val := by
    rw [hγ_eq, ← he_F]
    change (algebraMap F E e₀.val) • quatMap (algebraMap F E) d₀.val =
      quatMap (algebraMap F E) (algebraMap F D.Carrier e₀.val * d₀.val)
    rcases d₀.val with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, Algebra.smul_def]
  have hk_quat := stab_hk_quat hg hγ_d₀'
  refine ⟨⟨d₀', hd₀'_pos⟩, hd₀'_nrd, hγ_d₀', quatIncl_mem_adelicOrderUnits hfac_k hk_quat,
    fun u hu ↦ stab_center_ne_neg_one 𝒪 hNeat hγ hd₀'_nrd hk_quat hu⟩

end Lib.HilbertGalois.Carayol
