module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section LocalRamHelpers
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma quadExt_fixed_mem_range {d : ℕ} (hd : 0 < d)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {z : quadExtField F d} (hz : quadExtGalAut F d z = z) :
    z ∈ Set.range (algebraMap F (quadExtField F d)) := by
  have hint : IsIntegral F (Rational.realQuadSqrt d) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (d : F), Polynomial.monic_X_pow_sub_C _ two_ne_zero,
      by simp [Rational.realQuadSqrt_sq]⟩
  let pb := IntermediateField.adjoin.powerBasis hint
  obtain ⟨p, _, hp⟩ := pb.exists_eq_aeval z
  let P : Polynomial F := Polynomial.X ^ 2 - Polynomial.C (d : F)
  have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  let q : Polynomial F := p %ₘ P
  have hq_deg : q.natDegree ≤ 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt := Polynomial.natDegree_lt_natDegree hq0 (Polynomial.degree_modByMonic_lt p hP_mon)
      have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (d : F)
      omega
  have hz_eq : z = algebraMap F (quadExtField F d) (q.coeff 0) +
      algebraMap F (quadExtField F d) (q.coeff 1) * quadExtSqrtMem F d := by
    have hgen : (pb.gen : quadExtField F d) = quadExtSqrtMem F d := rfl
    have hsq : pb.gen ^ 2 = (d : _) := by
      ext; exact Rational.realQuadSqrt_sq d
    have hP0 : Polynomial.aeval pb.gen P = 0 := by
      simp [P, hsq]
    have hdiv := congrArg (Polynomial.aeval pb.gen) (Polynomial.modByMonic_add_div p P)
    rw [map_add, map_mul, hP0, zero_mul, add_zero] at hdiv
    have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hq_deg
    rw [hp, ← hdiv, show p %ₘ P = q from rfl]
    conv_lhs => rw [hq_eq]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hgen]
    exact add_comm _ _
  have hσz : quadExtGalAut F d z = algebraMap F (quadExtField F d) (q.coeff 0) -
      algebraMap F (quadExtField F d) (q.coeff 1) * quadExtSqrtMem F d := by
    rw [hz_eq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσ]; ring
  rw [hz] at hσz
  have h2b : 2 * (algebraMap F (quadExtField F d) (q.coeff 1) * quadExtSqrtMem F d) = 0 := by
    linear_combination hσz - hz_eq
  have hsqrt_ne : quadExtSqrtMem F d ≠ 0 := fun h0 ↦ by
    have hsq0 : quadExtSqrtMem F d ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
    have hsqd : quadExtSqrtMem F d ^ 2 = (d : quadExtField F d) := by
      ext; exact Rational.realQuadSqrt_sq d
    rw [hsq0] at hsqd
    exact (Nat.cast_ne_zero.mpr hd.ne') hsqd.symm
  have hb0 : q.coeff 1 = 0 := by
    have hmul0 := (mul_eq_zero.mp h2b).resolve_left two_ne_zero
    exact (FaithfulSMul.algebraMap_injective F (quadExtField F d))
      (by simpa using (mul_eq_zero.mp hmul0).resolve_right hsqrt_ne)
  refine ⟨q.coeff 0, ?_⟩
  rw [hz_eq, hb0, RingHom.map_zero, zero_mul, add_zero]

lemma exists_anti_uniformizer {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    ∃ π : (New.LocField w)ˣ,
      Valued.v (π : New.LocField w) = WithZero.exp (-1) ∧
      New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w) := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  let ϖ₀ : New.LocField w := (New.uniformizer w).val
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have h2w : Valued.v (2 : New.LocField w) = 1 := by
    have h2v := v_two_eq_one_of_ram hd8 w hram
    rw [show (2 : New.LocField w) = ι (2 : New.LocField (w.below F)) by rw [map_ofNat],
      v_locMap_ram_eq_sq w hram, h2v, one_pow]
  have hnot : Valued.v (ϖ₀ - σ ϖ₀) = WithZero.exp (-1) := by
    have hle : Valued.v (ϖ₀ - σ ϖ₀) ≤ WithZero.exp (-1) := by
      rw [sub_eq_add_neg]
      refine (Valuation.map_add _ _ _).trans (max_le (by simp [ϖ₀, New.v_uniformizer]) ?_)
      rw [Valuation.map_neg, hσv]; simp [ϖ₀, New.v_uniformizer]
    refine le_antisymm hle ?_
    by_contra! hlt
    have hsum_val : Valued.v (ϖ₀ + σ ϖ₀) = WithZero.exp (-1) := by
      have h2eq : ϖ₀ + σ ϖ₀ = 2 * ϖ₀ - (ϖ₀ - σ ϖ₀) := by ring
      have h2ϖ : Valued.v (2 * ϖ₀) = WithZero.exp (-1) := by
        rw [map_mul, h2w, one_mul]; simp [ϖ₀, New.v_uniformizer]
      rw [h2eq, sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by
        rw [Valuation.map_neg, h2ϖ]; exact hlt.ne'), h2ϖ, Valuation.map_neg]
      exact max_eq_left hlt.le
    let U : Set (New.LocField w) := {y | Valued.v (y - ϖ₀) < WithZero.exp (-1)}
    have hU_open : IsOpen U :=
      (New.isOpen_v_lt (w := w) (WithZero.exp (-1))).preimage (continuous_sub_right ϖ₀)
    obtain ⟨z, hzU⟩ := (w.denseRange_algebraMap (quadExtField F d)).exists_mem_open hU_open
      ⟨ϖ₀, by simp [U, WithZero.exp_pos]⟩
    let zw : New.LocField w := algebraMap (quadExtField F d) (New.LocField w) z
    have hsub1 : Valued.v (zw - ϖ₀) < WithZero.exp (-1) := hzU
    have hsub2 : Valued.v (σ zw - σ ϖ₀) < WithZero.exp (-1) := by
      rw [← map_sub, hσv]; exact hsub1
    let z₀ : quadExtField F d := z + quadExtGalAut F d z
    have hz₀_fix : quadExtGalAut F d z₀ = z₀ := by
      simp [z₀, map_add, quadExtGalAut_sq F hσ, add_comm]
    obtain ⟨a, ha⟩ := quadExt_fixed_mem_range hd hσ hz₀_fix
    have hz₀_w : algebraMap (quadExtField F d) (New.LocField w) z₀ =
        ι (algebraMap F (New.LocField (w.below F)) a) := by
      rw [← ha, New.locMap_algebraMap,
        (IsScalarTower.algebraMap_apply F (quadExtField F d) (New.LocField w) a).symm]
    have hdiff_sum : Valued.v (algebraMap (quadExtField F d) (New.LocField w) z₀ - (ϖ₀ + σ ϖ₀)) <
        WithZero.exp (-1) := by
      have hzw_eq : algebraMap (quadExtField F d) (New.LocField w) z₀ = zw + σ zw := by
        simp [z₀, zw, σ, New.locMap_algebraMap, map_add]
      rw [hzw_eq, show (zw + σ zw) - (ϖ₀ + σ ϖ₀) = (zw - ϖ₀) + (σ zw - σ ϖ₀) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hsub1 hsub2)
    have hval_z₀ : Valued.v (algebraMap (quadExtField F d) (New.LocField w) z₀) = WithZero.exp (-1) := by
      rw [show algebraMap (quadExtField F d) (New.LocField w) z₀ =
          (ϖ₀ + σ ϖ₀) + (algebraMap (quadExtField F d) (New.LocField w) z₀ - (ϖ₀ + σ ϖ₀)) by ring,
        Valued.v.map_add_of_distinct_val (by rw [hsum_val]; exact hdiff_sum.ne'), hsum_val]
      exact max_eq_left (hsum_val ▸ hdiff_sum.le)
    rw [hz₀_w, v_locMap_ram_eq_sq w hram] at hval_z₀
    have hx0 : Valued.v (algebraMap F (New.LocField (w.below F)) a) ≠ 0 := fun h0 ↦
      WithZero.exp_ne_zero (by rw [← hval_z₀, h0, zero_pow two_ne_zero])
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hx0
    rw [← hk, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hval_z₀
    have hlog : (2 : ℤ) * Multiplicative.toAdd k = -1 := by
      simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hval_z₀
    omega
  let πu : (New.LocField w)ˣ :=
    Units.mk0 (ϖ₀ - σ ϖ₀) (Valued.v.zero_iff.not.mp (by rw [hnot]; exact WithZero.exp_ne_zero))
  refine ⟨πu, hnot, ?_⟩
  change σ (ϖ₀ - σ ϖ₀) = -(ϖ₀ - σ ϖ₀)
  rw [map_sub, locMap_gal_sq hσ w hwσ]; ring

lemma v_locMap_add_anti {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) {π : (New.LocField w)ˣ}
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (a b : New.LocField (w.below F)) :
    Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl a +
        New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) =
      max (Valued.v a ^ 2) (Valued.v b ^ 2 * WithZero.exp (-1)) := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl
  by_cases ha : a = 0
  · subst ha; simp [v_locMap_ram_eq_sq w hram, hπv]
  · by_cases hb : b = 0
    · subst hb; simp [v_locMap_ram_eq_sq w hram]
    · have ha0 : Valued.v a ≠ 0 := Valued.v.zero_iff.not.mpr ha
      have hb0 : Valued.v b ≠ 0 := Valued.v.zero_iff.not.mpr hb
      obtain ⟨ka, hka⟩ := WithZero.ne_zero_iff_exists.mp ha0
      obtain ⟨kb, hkb⟩ := WithZero.ne_zero_iff_exists.mp hb0
      have hne : Valued.v (ι a) ≠ Valued.v (ι b * (π : New.LocField w)) := by
        rw [map_mul, v_locMap_ram_eq_sq w hram, v_locMap_ram_eq_sq w hram, hπv, ← hka, ← hkb]
        intro heq
        rw [WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul,
          WithZero.coe_inj] at heq
        have hlog := congrArg Multiplicative.toAdd heq
        simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        omega
      rw [Valued.v.map_add_of_distinct_val hne, map_mul, v_locMap_ram_eq_sq w hram,
        v_locMap_ram_eq_sq w hram, hπv]

lemma locMap_add_anti_eq_zero {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) {π : (New.LocField w)ˣ}
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    {a b : New.LocField (w.below F)}
    (h : New.locMap (algebraMap F (quadExtField F d)) rfl a +
        New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w) = 0) :
    a = 0 ∧ b = 0 := by
  have hv0 : max (Valued.v a ^ 2) (Valued.v b ^ 2 * WithZero.exp (-1)) = 0 := by
    rw [← v_locMap_add_anti w hram hπv a b, h, Valuation.map_zero]
  have h1 : Valued.v a ^ 2 = 0 := le_antisymm ((le_max_left _ _).trans_eq hv0) zero_le
  have h2 : Valued.v b ^ 2 * WithZero.exp (-1) = 0 :=
    le_antisymm ((le_max_right _ _).trans_eq hv0) zero_le
  exact ⟨Valued.v.zero_iff.mp (eq_zero_of_pow_eq_zero h1),
    Valued.v.zero_iff.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_right WithZero.exp_ne_zero))⟩

lemma locMap_add_anti_val_le_one {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) {π : (New.LocField w)ˣ}
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (a b : New.LocField (w.below F)) :
    Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl a +
        New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) ≤ 1 ↔
      Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 := by
  rw [v_locMap_add_anti w hram hπv, max_le_iff]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · by_contra! hgt
      have hgt2 : (1 : WithZero (Multiplicative ℤ)) < Valued.v a ^ 2 := by
        rw [pow_two]; simpa using mul_lt_mul'' hgt hgt
      exact not_lt_of_ge ha hgt2
    · by_contra! hgt
      have hb0 : Valued.v b ≠ 0 := (zero_lt_one.trans hgt).ne'
      obtain ⟨kb, hkb⟩ := WithZero.ne_zero_iff_exists.mp hb0
      rw [← hkb] at hgt hb
      rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hgt
      have hk_pos : 0 < Multiplicative.toAdd kb := hgt
      rw [WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one,
        WithZero.coe_le_coe] at hb
      have hlog := Multiplicative.toAdd_le.mpr hb
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at hlog
      omega
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rw [pow_two]; simpa using mul_le_mul' ha ha
    · have hb2 : Valued.v b ^ 2 ≤ 1 := by rw [pow_two]; simpa using mul_le_mul' hb hb
      calc Valued.v b ^ 2 * WithZero.exp (-1) ≤ 1 * 1 := mul_le_mul' hb2 (by simp)
        _ = 1 := by simp

lemma locMap_fixed_mem_range {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {y : New.LocField w}
    (hy : New.locMap (quadExtGalAut F d).toRingHom hwσ y = y) :
    ∃ a : New.LocField (w.below F),
      New.locMap (algebraMap F (quadExtField F d)) rfl a = y := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  have hσv : ∀ t : New.LocField w, Valued.v (σ t) = Valued.v t :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have h2v : Valued.v (2 : New.LocField (w.below F)) = 1 := v_two_eq_one_of_ram hd8 w hram
  have h2w : Valued.v (2 : New.LocField w) = 1 := by
    rw [show (2 : New.LocField w) = ι (2 : New.LocField (w.below F)) by rw [map_ofNat],
      v_locMap_ram_eq_sq w hram, h2v, one_pow]
  have h2ne_w : (2 : New.LocField w) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [h2w]; exact one_ne_zero)
  have happrox : ∀ n : ℕ, ∃ a : New.LocField (w.below F),
      Valued.v (ι a - y) < WithZero.exp (-(n : ℤ)) := by
    intro n
    let U : Set (New.LocField w) := {t | Valued.v (t - y) < WithZero.exp (-(n : ℤ))}
    have hU_open : IsOpen U :=
      (New.isOpen_v_lt (w := w) (WithZero.exp (-(n : ℤ)))).preimage (continuous_sub_right y)
    obtain ⟨z, hzU⟩ := (w.denseRange_algebraMap (quadExtField F d)).exists_mem_open hU_open
      ⟨y, by simp [U, WithZero.exp_pos]⟩
    let z₀ : quadExtField F d := (z + quadExtGalAut F d z) / 2
    have hz₀_fix : quadExtGalAut F d z₀ = z₀ := by
      simp [z₀, map_div₀, map_add, map_ofNat, quadExtGalAut_sq F hσ, add_comm]
    obtain ⟨a, ha⟩ := quadExt_fixed_mem_range hd hσ hz₀_fix
    refine ⟨algebraMap F (New.LocField (w.below F)) a, ?_⟩
    have hι_eq : ι (algebraMap F (New.LocField (w.below F)) a) =
        (algebraMap (quadExtField F d) (New.LocField w) z +
          σ (algebraMap (quadExtField F d) (New.LocField w) z)) / 2 := by
      rw [New.locMap_algebraMap, ha]
      simp [z₀, σ, map_div₀, map_add, map_ofNat, New.locMap_algebraMap]
    have hdiff_eq : ι (algebraMap F (New.LocField (w.below F)) a) - y =
        ((algebraMap (quadExtField F d) (New.LocField w) z - y) +
          σ (algebraMap (quadExtField F d) (New.LocField w) z - y)) / 2 := by
      rw [hι_eq, map_sub, hy]
      field_simp [h2ne_w]
      ring
    rw [hdiff_eq, map_div₀, h2w, div_one]
    have h1 : Valued.v (algebraMap (quadExtField F d) (New.LocField w) z - y) <
        WithZero.exp (-(n : ℤ)) := hzU
    have h2 : Valued.v (σ (algebraMap (quadExtField F d) (New.LocField w) z - y)) <
        WithZero.exp (-(n : ℤ)) := by rw [hσv]; exact h1
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
  choose u hu using happrox
  have h_cauchy : CauchySeq u := by
    rw [cauchySeq_iff]
    intro s hs
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity (New.LocField (w.below F)) _).mem_iff.mp hs
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    let N : ℕ := Int.toNat (1 - 2 * Multiplicative.toAdd k)
    refine ⟨N, fun m hm n hn ↦ hγ ?_⟩
    change Valued.v.restrict (u n - u m) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hm_lt : Valued.v (ι (u m) - y) < WithZero.exp (-(N : ℤ)) :=
      (hu m).trans_le (WithZero.exp_le_exp.mpr (by omega))
    have hn_lt : Valued.v (ι (u n) - y) < WithZero.exp (-(N : ℤ)) :=
      (hu n).trans_le (WithZero.exp_le_exp.mpr (by omega))
    have hι_lt : Valued.v (ι (u n - u m)) < WithZero.exp (-(N : ℤ)) := by
      rw [map_sub, show ι (u n) - ι (u m) = (ι (u n) - y) - (ι (u m) - y) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hn_lt (by rwa [Valuation.map_neg]))
    have h_exp : WithZero.exp (-(N : ℤ)) <
        (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ^ 2 := by
      rw [← hk, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
      change -(N : ℤ) < Multiplicative.toAdd (k ^ 2)
      rw [toAdd_pow, nsmul_eq_mul]
      omega
    have hsq_lt : Valued.v (u n - u m) ^ 2 <
        (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ^ 2 := by
      rw [← v_locMap_ram_eq_sq w hram]
      exact hι_lt.trans h_exp
    by_contra! hge
    exact not_lt_of_ge (pow_le_pow_left' hge 2) hsq_lt
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hι_tend : Filter.Tendsto (fun n ↦ ι (u n)) Filter.atTop (nhds (ι a)) :=
    (New.continuous_locMap _ rfl).continuousAt.tendsto.comp ha
  have hy_tend : Filter.Tendsto (fun n ↦ ι (u n)) Filter.atTop (nhds y) := by
    rw [← tendsto_sub_nhds_zero_iff,
      (Valued.hasBasis_nhds_zero (New.LocField w) _).tendsto_right_iff]
    intro γ _
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    let N : ℕ := Int.toNat (1 - Multiplicative.toAdd k)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    change Valued.v.restrict (ι (u n) - y) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine (hu n).trans ?_
    rw [← hk, WithZero.exp, WithZero.coe_lt_coe]
    change -(n : ℤ) < Multiplicative.toAdd k
    omega
  exact ⟨a, tendsto_nhds_unique hι_tend hy_tend⟩

lemma locMap_basis_decomp {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ}
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (x : New.LocField w) :
    ∃! p : New.LocField (w.below F) × New.LocField (w.below F),
      x = New.locMap (algebraMap F (quadExtField F d)) rfl p.1 +
          New.locMap (algebraMap F (quadExtField F d)) rfl p.2 * (π : New.LocField w) := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  have h2ne : (2 : New.LocField w) ≠ 0 := by
    have h2v := v_two_eq_one_of_ram hd8 w hram
    have h2w : Valued.v (2 : New.LocField w) = 1 := by
      rw [show (2 : New.LocField w) = ι (2 : New.LocField (w.below F)) by rw [map_ofNat],
        v_locMap_ram_eq_sq w hram, h2v, one_pow]
    exact Valued.v.zero_iff.not.mp (by rw [h2w]; exact one_ne_zero)
  have hσ2 : σ 2 = 2 := map_ofNat σ 2
  have hy1 : σ ((x + σ x) / 2) = (x + σ x) / 2 := by
    rw [map_div₀, map_add, locMap_gal_sq hσ w hwσ, hσ2, add_comm]
  have hy2 : σ ((x - σ x) / (2 * (π : New.LocField w))) =
      (x - σ x) / (2 * (π : New.LocField w)) := by
    rw [map_div₀, map_sub, locMap_gal_sq hσ w hwσ, map_mul, hσ2, hπσ]
    field_simp [h2ne, π.ne_zero]
    ring
  obtain ⟨a, ha⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hy1
  obtain ⟨b, hb⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hy2
  have hx_eq : ι a + ι b * (π : New.LocField w) = x := by
    rw [ha, hb]; field_simp [h2ne, π.ne_zero]; ring
  refine ⟨(a, b), hx_eq.symm, ?_⟩
  rintro ⟨a', b'⟩ h'
  have hsub : ι (a - a') + ι (b - b') * (π : New.LocField w) = 0 := by
    dsimp only at h'
    rw [map_sub, map_sub]
    calc ι a - ι a' + (ι b - ι b') * (π : New.LocField w)
        = (ι a + ι b * (π : New.LocField w)) - (ι a' + ι b' * (π : New.LocField w)) := by ring
      _ = x - x := by rw [hx_eq, ← h']
      _ = 0 := sub_self x
  obtain ⟨ha0, hb0⟩ := locMap_add_anti_eq_zero w hram hπv hsub
  exact Prod.ext (sub_eq_zero.mp ha0).symm (sub_eq_zero.mp hb0).symm

end LocalRamHelpers

end Lib.HilbertGalois.QBCR
