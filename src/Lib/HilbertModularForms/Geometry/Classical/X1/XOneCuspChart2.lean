module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Second Cusp Chart Invariants & Helpers

Proves `cusp₂_atPrime_props` (including `IsRegularRing` & `CharZero` of the width-`1`
cusp quotient `O[X]/(X² + 11X - 1)`, and `c₄, c₆, Δ` unit conditions when `IsUnit (5 : O)`),
along with `Smooth` and `StandardEtalePair` helpers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Polynomial

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma smooth_polynomial {O : Type} [CommRing O] : Algebra.Smooth O (Polynomial O) := by
  have hsm : Algebra.IsStandardSmoothOfRelativeDimension 1 O (Polynomial O) := by
    have hmv : Algebra.IsStandardSmoothOfRelativeDimension 1 O (MvPolynomial (Fin 1) O) :=
      Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      ((MvPolynomial.finSuccEquiv O 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv O (Fin 0))))
  have _ : Algebra.IsStandardSmooth O (Polynomial O) := hsm.isStandardSmooth
  infer_instance

lemma smooth_localizationAway {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Algebra.Smooth O R] (r : R) (S : Type) [CommRing S] [Algebra R S] [Algebra O S]
    [IsScalarTower O R S] [IsLocalization.Away r S] : Algebra.Smooth O S := by
  have _ : Algebra.Etale R S := Algebra.Etale.of_isLocalizationAway r
  exact Algebra.Smooth.comp O R S

lemma specMap_smooth_of_algebraSmooth {O T : Type} [CommRing O] [CommRing T] [Algebra O T]
    [Algebra.Smooth O T] : Smooth (Spec.algebraMap O T) := by
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

lemma etale_adjoinRoot_of_standardEtalePair {R : Type} [CommRing R]
    (P : StandardEtalePair R) (h1 : P.g = 1) : Algebra.Etale R (AdjoinRoot P.f) := by
  let L := Localization.Away ((AdjoinRoot.mk P.f) P.g)
  have hunit : IsUnit ((AdjoinRoot.mk P.f) P.g) := by rw [h1, map_one]; exact isUnit_one
  let fwd : L →ₐ[R] AdjoinRoot P.f :=
    IsLocalization.Away.liftAlgHom ((AdjoinRoot.mk P.f) P.g) (f := AlgHom.id R _) hunit
  let bwd : AdjoinRoot P.f →ₐ[R] L := IsScalarTower.toAlgHom R (AdjoinRoot P.f) L
  have he : P.Ring ≃ₐ[R] AdjoinRoot P.f := by
    refine P.equivAwayAdjoinRoot.trans (AlgEquiv.ofAlgHom fwd bwd ?_ ?_)
    · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro r
        change fwd (algebraMap (AdjoinRoot P.f) L (algebraMap R (AdjoinRoot P.f) r)) = _
        exact (IsLocalization.lift_eq _ _).trans (by simp)
      · change fwd (algebraMap (AdjoinRoot P.f) L (AdjoinRoot.root P.f)) = AdjoinRoot.root P.f
        exact IsLocalization.lift_eq _ (AdjoinRoot.root P.f)
    · apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (.powers ((AdjoinRoot.mk P.f) P.g))
      apply RingHom.ext; intro x
      change algebraMap (AdjoinRoot P.f) L (fwd (algebraMap (AdjoinRoot P.f) L x)) = _
      exact congrArg (algebraMap (AdjoinRoot P.f) L) (IsLocalization.lift_eq _ x)
  exact Algebra.Etale.of_equiv he

lemma isUnit_of_pow_ne_zero {R : Type} [CommRing R] {x : R} {n : ℕ} (hn : n ≠ 0)
    (h : IsUnit (x ^ n)) : IsUnit x := by
  have hx : x * x ^ (n - 1) = x ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  exact isUnit_of_mul_isUnit_left (hx.symm ▸ h)

lemma monic_quad_sub {R : Type} [CommRing R] (c : R) :
    (Polynomial.X ^ 2 + 11 * Polynomial.X - Polynomial.C c).Monic := by
  rw [add_sub_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)

lemma cusp₂_atPrime_props {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (h5 : IsUnit (5 : O)) (𝔭 : Ideal (cuspBase₂ O)) [𝔭.IsPrime]
    (hf : cuspParam₂ O ∈ 𝔭) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
      1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧ ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧
      IsRegularRing (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBase₂ O) (Localization.AtPrime 𝔭) (cuspParam₂ O)}) ∧
      CharZero (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBase₂ O) (Localization.AtPrime 𝔭) (cuspParam₂ O)}) ∧
      IsUnit (algebraMap (cuspBase₂ O) (Localization.AtPrime 𝔭) (cuspCurve₂ O).c₄) ∧
      IsUnit (algebraMap (cuspBase₂ O) (Localization.AtPrime 𝔭) (cuspCurve₂ O).c₆) ∧
      ∃ u : (Localization.AtPrime 𝔭)ˣ,
        algebraMap (cuspBase₂ O) (Localization.AtPrime 𝔭) (cuspCurve₂ O).Δ =
          (u : Localization.AtPrime 𝔭) *
            (algebraMap (cuspBase₂ O) (Localization.AtPrime 𝔭) (cuspParam₂ O)) ^ 1 := by
  have hg_ne : (Polynomial.X : Polynomial O) ≠ 0 := Polynomial.X_ne_zero
  have _ : IsDomain (cuspBase₂ O) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
  have hf0 : cuspParam₂ O ≠ 0 := by
    intro h
    have hp0 : (Polynomial.X ^ 2 + 11 * Polynomial.X - 1 : Polynomial O) = 0 :=
      IsLocalization.injective (cuspBase₂ O)
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne)) (h.trans (map_zero _).symm)
    have hc := congrArg (fun p : Polynomial O ↦ p.eval 0) hp0
    simp at hc
  have hreg := cusp_atPrime_regular_dim (O := O) Polynomial.X 𝔭 hf hf0
  let p_f2 : Polynomial O := Polynomial.X ^ 2 + 11 * Polynomial.X - 1
  have hmonic : p_f2.Monic := monic_quad_sub 1
  let Q := Polynomial O ⧸ Ideal.span {p_f2}
  have hu125 : IsUnit (125 : O) := by
    simpa [show (125 : O) = 5 ^ 3 by norm_num] using h5.pow 3
  let P : StandardEtalePair O :=
    { f := p_f2
      monic_f := hmonic
      g := 1
      cond := by
        refine ⟨Polynomial.C ((hu125.unit⁻¹ : Oˣ) : O) * (2 * Polynomial.X + 11),
          Polynomial.C ((-4 : O) * (hu125.unit⁻¹ : Oˣ)), 1, ?_⟩
        have h125 : Polynomial.C ((hu125.unit⁻¹ : Oˣ) : O) * 125 = 1 := by
          rw [← map_ofNat Polynomial.C 125, ← map_mul]
          have : ((hu125.unit⁻¹ : Oˣ) : O) * 125 = 1 := hu125.unit.inv_mul
          rw [this, map_one]
        have hd : Polynomial.derivative p_f2 = 2 * Polynomial.X + 11 := by
          simp [p_f2, Polynomial.derivative_sub, Polynomial.derivative_add]; ring
        rw [hd, pow_one, map_mul, map_neg, map_ofNat]
        linear_combination h125 }
  have _ : Algebra.Etale O (AdjoinRoot P.f) := etale_adjoinRoot_of_standardEtalePair P rfl
  let fwdQ : AdjoinRoot P.f →ₐ[O] Q :=
    AdjoinRoot.liftAlgHom P.f (Algebra.ofId O Q) (Ideal.Quotient.mk _ Polynomial.X) (by
      dsimp only [P, p_f2]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_mul, Polynomial.eval₂_ofNat, Polynomial.eval₂_X, Polynomial.eval₂_one]
      rw [← map_pow, ← map_ofNat (Ideal.Quotient.mk _) 11, ← map_mul, ← map_add,
        ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
  let bwdQ : Q →ₐ[O] AdjoinRoot P.f :=
    Ideal.Quotient.liftₐ _ (AdjoinRoot.mkₐ P.f) fun a ha ↦ by
      rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
      change AdjoinRoot.mk P.f p_f2 * AdjoinRoot.mk P.f q = 0
      rw [AdjoinRoot.mk_self, zero_mul]
  have heAQ : AdjoinRoot P.f ≃ₐ[O] Q := by
    refine AlgEquiv.ofAlgHom fwdQ bwdQ ?_ ?_
    · apply AlgHom.toRingHom_injective; apply Ideal.Quotient.ringHom_ext; apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro x; simp [fwdQ, bwdQ]; rfl
      · simp [fwdQ, bwdQ, AdjoinRoot.mk_X]
    · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext; intro x; simp [fwdQ, bwdQ]
      · simp only [RingHom.coe_coe, AlgHom.comp_apply, AlgHom.id_apply, fwdQ,
          AdjoinRoot.liftAlgHom_root, bwdQ]
        exact AdjoinRoot.mk_X
  have _ : Algebra.Etale O Q := Algebra.Etale.of_equiv heAQ
  have _ : IsRegularRing Q := @TauCeti.IsRegularRing.of_smooth O Q _ _ _ _ inferInstance
  have _ : CharZero Q := by
    refine ⟨fun a b hab ↦ ?_⟩
    have hdiff : ((Ideal.Quotient.mk (Ideal.span {p_f2})) (Polynomial.C ((a : O) - (b : O)))) = 0 := by
      rw [map_sub]; simpa [sub_eq_zero] using hab
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
    rcases hdiff with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      have h0 : (a : O) - (b : O) = 0 := by simpa using congrArg (fun p : Polynomial O ↦ p.coeff 0) hq
      exact Nat.cast_injective (sub_eq_zero.mp h0)
    · exfalso
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_C, hmonic.natDegree_mul' hq0] at hdeg
      have hpf_deg : p_f2.natDegree = 2 := by dsimp [p_f2]; compute_degree!
      omega
  have hX_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {p_f2}) Polynomial.X : Q) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {p_f2}) (Polynomial.X + 11)) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by dsimp [p_f2]; ring⟩
  let R := cuspBase₂ O
  let φ : R →+* Q := IsLocalization.Away.lift (x := Polynomial.X)
    (g := Ideal.Quotient.mk (Ideal.span {p_f2})) hX_unit
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨algebraMap (Polynomial O) R p, by dsimp only [φ]; rw [IsLocalization.Away.lift_eq]⟩
  have hker : RingHom.ker φ = Ideal.span {cuspParam₂ O} := by
    apply le_antisymm
    · intro x hx_ker
      rw [RingHom.mem_ker] at hx_ker
      obtain ⟨⟨p, s⟩, hxp⟩ :=
        IsLocalization.mk'_surjective (Submonoid.powers (Polynomial.X : Polynomial O)) x
      dsimp only at hxp
      rcases s with ⟨_, n, rfl⟩
      let sxn : Submonoid.powers (Polynomial.X : Polynomial O) := ⟨Polynomial.X ^ n, n, rfl⟩
      change IsLocalization.mk' R p sxn = x at hxp
      rw [← hxp] at hx_ker ⊢
      have hmk_p : Ideal.Quotient.mk (Ideal.span {p_f2}) p = 0 := by
        have h1 : φ (IsLocalization.mk' R p sxn * algebraMap (Polynomial O) R (Polynomial.X ^ n)) = 0 := by
          rw [map_mul, hx_ker, zero_mul]
        have h2 : IsLocalization.mk' R p sxn * algebraMap (Polynomial O) R (Polynomial.X ^ n) =
            algebraMap (Polynomial O) R p := by
          rw [mul_comm]; exact IsLocalization.mk'_spec' R p sxn
        rw [h2] at h1
        dsimp only [φ] at h1; rw [IsLocalization.Away.lift_eq] at h1; exact h1
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk_p
      rcases hmk_p with ⟨q, hq⟩
      have hmul : IsLocalization.mk' R p sxn = cuspParam₂ O * IsLocalization.mk' R q sxn := by
        apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
        rw [hq, map_mul, cuspParam₂, mul_comm (algebraMap (Polynomial O) R p_f2), mul_assoc]
        change _ = algebraMap (Polynomial O) R p_f2 *
          (IsLocalization.mk' R q sxn * algebraMap (Polynomial O) R (sxn : Polynomial O))
        rw [IsLocalization.mk'_spec, mul_comm]
      rw [hmul, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change cuspParam₂ O ∈ RingHom.ker φ
      rw [RingHom.mem_ker]; dsimp only [φ, cuspParam₂]; rw [IsLocalization.Away.lift_eq]
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hq_prime : (Ideal.map φ 𝔭).IsPrime := ideal_map_isPrime_of_ker_le 𝔭 hf φ hsurj hker
  obtain ⟨e_loc⟩ := localization_quotient_span_ringEquiv 𝔭 hf φ hsurj hker
  let B := Localization.AtPrime (Ideal.map φ 𝔭)
  have _ : IsRegularRing B := TauCeti.IsRegularRing.of_isLocalization (Ideal.map φ 𝔭).primeCompl _
  have hB_char0 : CharZero B := by
    refine charZero_of_inj_zero fun n hn ↦ ?_
    have hn' : algebraMap Q B (n : Q) = 0 := by simpa using hn
    rw [IsLocalization.map_eq_zero_iff (Ideal.map φ 𝔭).primeCompl B (n : Q)] at hn'
    rcases hn' with ⟨s, hsn⟩
    obtain ⟨r, hr_eq⟩ := Ideal.Quotient.mk_surjective (s : Q)
    let r' := r %ₘ p_f2
    have hr'_eq : Ideal.Quotient.mk (Ideal.span {p_f2}) r' = (s : Q) := by
      rw [← hr_eq, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      dsimp only [r']
      exact ⟨-(r /ₘ p_f2), by rw [eq_sub_of_add_eq (Polynomial.modByMonic_add_div r p_f2)]; ring⟩
    have hr'_ne : r' ≠ 0 := fun hr0 ↦ s.2 (by
      change (s : Q) ∈ Ideal.map φ 𝔭
      rw [← hr'_eq, hr0, map_zero]; exact Ideal.zero_mem _)
    have hmul0 : Ideal.Quotient.mk (Ideal.span {p_f2}) (r' * Polynomial.C (n : O)) = 0 := by
      rw [map_mul, hr'_eq]; simpa [mul_comm] using hsn
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmul0
    rcases hmul0 with ⟨q, hq⟩
    by_contra hn0
    have hnO : (n : O) ≠ 0 := fun h ↦ hn0 (Nat.cast_injective (R := O) (by simpa using h))
    have hq0 : q ≠ 0 := fun hq_eq ↦ by
      rw [hq_eq, mul_zero] at hq
      exact (mul_ne_zero hr'_ne (Polynomial.C_ne_zero.mpr hnO)) hq
    have hdeg := congrArg Polynomial.natDegree hq
    rw [hmonic.natDegree_mul' hq0] at hdeg
    have hpf_deg : p_f2.natDegree = 2 := by dsimp [p_f2]; compute_degree!
    have hp_ne1 : p_f2 ≠ 1 := fun h1 ↦ by simp [h1] at hpf_deg
    have hr'_deg : r'.natDegree < 2 := hpf_deg ▸ Polynomial.natDegree_modByMonic_lt r hmonic hp_ne1
    have hle : (r' * Polynomial.C (n : O)).natDegree ≤ r'.natDegree := by
      calc (r' * Polynomial.C (n : O)).natDegree ≤ r'.natDegree + (Polynomial.C (n : O)).natDegree :=
            Polynomial.natDegree_mul_le
        _ = r'.natDegree := by rw [Polynomial.natDegree_C, add_zero]
    omega
  have hquot_reg : IsRegularRing (Localization.AtPrime 𝔭 ⧸
      Ideal.span {algebraMap R (Localization.AtPrime 𝔭) (cuspParam₂ O)}) :=
    IsRegularRing.of_ringEquiv e_loc.symm
  have hquot_char0 : CharZero (Localization.AtPrime 𝔭 ⧸
      Ideal.span {algebraMap R (Localization.AtPrime 𝔭) (cuspParam₂ O)}) := by
    refine ⟨fun a b hab ↦ ?_⟩
    have he := congrArg e_loc hab
    rw [map_natCast, map_natCast] at he
    exact @Nat.cast_injective B _ hB_char0 _ _ he
  let A := Localization.AtPrime 𝔭
  let f2A := algebraMap R A (cuspParam₂ O)
  have hf2A_mem : f2A ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 (cuspParam₂ O)).mpr hf
  let tR : R := algebraMap (Polynomial O) R Polynomial.X
  have htR_unit : IsUnit tR := IsLocalization.Away.algebraMap_isUnit (S := R) Polynomial.X
  have h5t2_unit : IsUnit (algebraMap R A (5 * tR ^ 2)) := by
    have h := ((h5.map (algebraMap O R)).mul (htR_unit.pow 2)).map (algebraMap R A)
    simpa [map_ofNat] using h
  have hc4 : IsUnit (algebraMap R A (cuspCurve₂ O).c₄) := by
    have hdiff : (cuspCurve₂ O).c₄ - 5 * tR ^ 2 = (tR ^ 2 + tR - 1) * cuspParam₂ O := by
      simp [cuspCurve₂, cuspParam₂, tR, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, map_ofNat]; ring
    have hm : algebraMap R A (cuspCurve₂ O).c₄ - algebraMap R A (5 * tR ^ 2) ∈
        IsLocalRing.maximalIdeal A := by
      rw [← map_sub, hdiff, map_mul]
      exact Ideal.mul_mem_left _ _ hf2A_mem
    exact isUnit_of_sub_mem_maximalIdeal h5t2_unit hm
  have hc6 : IsUnit (algebraMap R A (cuspCurve₂ O).c₆) := by
    have hΔ0 : (cuspCurve₂ O).Δ = -(tR ^ 5) * cuspParam₂ O := by
      simp [cuspCurve₂, cuspParam₂, tR, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_ofNat]; ring
    have hrel : (cuspCurve₂ O).c₄ ^ 3 - (cuspCurve₂ O).c₆ ^ 2 = 1728 * (cuspCurve₂ O).Δ := by
      simp [cuspCurve₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hm : algebraMap R A (cuspCurve₂ O).c₆ ^ 2 - algebraMap R A (cuspCurve₂ O).c₄ ^ 3 ∈
        IsLocalRing.maximalIdeal A := by
      have hneg : (cuspCurve₂ O).c₆ ^ 2 - (cuspCurve₂ O).c₄ ^ 3 =
          (-1728 * -(tR ^ 5)) * cuspParam₂ O := by linear_combination -hrel - 1728 * hΔ0
      rw [← map_pow, ← map_pow, ← map_sub, hneg, map_mul]
      exact Ideal.mul_mem_left _ _ hf2A_mem
    exact isUnit_of_pow_ne_zero (n := 2) (by decide)
      (isUnit_of_sub_mem_maximalIdeal (hc4.pow 3) hm)
  let uA := (((htR_unit.pow 5).neg).map (algebraMap R A)).unit
  have hΔ : algebraMap R A (cuspCurve₂ O).Δ = (uA : A) * f2A ^ 1 := by
    have hΔ0 : (cuspCurve₂ O).Δ = -(tR ^ 5) * cuspParam₂ O := by
      simp [cuspCurve₂, cuspParam₂, tR, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_ofNat]; ring
    rw [hΔ0, map_mul, pow_one]; rfl
  exact ⟨hreg.1, hreg.2.1, hreg.2.2, hquot_reg, hquot_char0, hc4, hc6, uA, hΔ⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
