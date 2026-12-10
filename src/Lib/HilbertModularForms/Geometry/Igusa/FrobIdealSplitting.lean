module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMField
import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMFieldSplitting
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Frobenius Ideal Splitting in `𝓞_K / p^n 𝓞_K`

Proves the trace identity `π + star π = -c`, quotient cardinality for `(k)` in a finite free
`ℤ`-algebra, and the CRT splitting `(p^n) = (p^n, π) ∩ (p^n, star π)` in `𝓞_K` with
`𝓞_F / p^n 𝓞_F ≃ 𝓞_K / (p^n, star π)`.
-/

@[expose] public section

noncomputable section

open NumberField Ideal IsDedekindDomain NNReal
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- Trace identity `π + star π = -c` in `𝓞 K`. -/
lemma frobRootInt_add_star (P : OrdinaryCMParams F p r m n a u) :
    P.frobRootInt + star P.frobRootInt = algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c) := by
  apply Subtype.ext
  change P.frobRoot + P.conjHom P.frobRoot = (algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c) : P.CMField)
  have hc : (algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c) : P.CMField) =
      -AdjoinRoot.of P.weilPoly (P.c : F) := by
    rw [map_neg]
    change -((algebraMap (𝓞 F) (𝓞 P.CMField) P.c : 𝓞 P.CMField) : P.CMField) = _
    rfl
  rw [hc, show P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot from
    AdjoinRoot.liftAlgHom_root _ _ _ _]
  ring

private lemma card_quot_natCast_span {R : Type} [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (k : ℕ) (hk : 0 < k) :
    Finite (R ⧸ Ideal.span {(k : R)}) ∧ Nat.card (R ⧸ Ideal.span {(k : R)}) = k ^ Module.finrank ℤ R := by
  have _ : NeZero k := ⟨hk.ne'⟩
  let b := Module.Free.chooseBasis ℤ R
  let f : R →+ (Module.Free.ChooseBasisIndex ℤ R → ZMod k) :=
    { toFun := fun x i ↦ (b.equivFun x i : ZMod k)
      map_zero' := by ext i; rw [map_zero, Pi.zero_apply, Int.cast_zero]; rfl
      map_add' := fun x y ↦ by ext i; rw [map_add, Pi.add_apply, Int.cast_add]; rfl }
  have hf_surj : Function.Surjective f := fun g ↦
    ⟨b.equivFun.symm (fun i ↦ ((g i).val : ℤ)), funext fun i ↦ by
      change ((b.equivFun (b.equivFun.symm (fun i ↦ ((g i).val : ℤ))) i : ℤ) : ZMod k) = g i
      rw [b.equivFun.apply_symm_apply, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hf_ker : f.ker = (Ideal.span {(k : R)}).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, funext_iff]
    change (∀ i, ((b.equivFun x i : ℤ) : ZMod k) = 0) ↔ x ∈ Ideal.span {(k : R)}
    simp_rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]
    refine ⟨fun h ↦ ⟨b.equivFun.symm (fun i ↦ b.equivFun x i / k), b.equivFun.injective ?_⟩, ?_⟩
    · ext i
      rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, b.equivFun.apply_symm_apply, nsmul_eq_mul]
      exact (Int.mul_ediv_cancel' (h i)).symm
    · rintro ⟨y, rfl⟩ i
      have hb : b.equivFun (k • y) i = (k : ℤ) * b.equivFun y i := by
        rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
      change (k : ℤ) ∣ b.equivFun ((k : R) * y) i
      rw [← nsmul_eq_mul, hb]; exact dvd_mul_right _ _
  have hcard1 : Finite (R ⧸ f.ker) ∧ Nat.card (R ⧸ f.ker) = k ^ Module.finrank ℤ R := by
    let eqv := QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj
    refine ⟨Equiv.finite_iff eqv.toEquiv |>.mpr inferInstance, ?_⟩
    rw [Nat.card_congr eqv.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Module.finrank_eq_card_basis b]
  change Finite (R ⧸ (Ideal.span {(k : R)}).toAddSubgroup) ∧
    Nat.card (R ⧸ (Ideal.span {(k : R)}).toAddSubgroup) = k ^ Module.finrank ℤ R
  rwa [← hf_ker]

/-- Ideal-theoretic splitting of `(p^n)` in `𝓞 K` into comaximal ideals `I₁ = (p^n, π)` and
`I₂ = (p^n, star π)`, with `𝓞 F / p^n 𝓞 F ≃ 𝓞 K / I₂`. -/
lemma frob_ideal_properties (P : OrdinaryCMParams F p r m n a u) :
    let J := Ideal.span {(p : 𝓞 P.CMField) ^ n}
    let I₁ := Ideal.span {(p : 𝓞 P.CMField) ^ n, P.frobRootInt}
    let I₂ := Ideal.span {(p : 𝓞 P.CMField) ^ n, star P.frobRootInt}
    I₁ ⊔ I₂ = ⊤ ∧ I₁ * I₂ ≤ J ∧
    (∀ x, star P.frobRootInt * x ∈ J → x ∈ I₁) ∧
    (∀ α : 𝓞 F, algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I₁ → α ∈ pPowIdeal F p n) ∧
    (∀ α : 𝓞 F, algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I₂ → α ∈ pPowIdeal F p n) ∧
    (∀ x : 𝓞 P.CMField, ∃ α : 𝓞 F, x - algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I₂) := by
  intro J I₁ I₂
  obtain ⟨uLift, huLift⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ pPowIdeal F p n)
  have huc : uLift * P.c + 1 ∈ pPowIdeal F p n := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_add, map_mul, map_one, huLift, P.c_mod_pPow, mul_neg, Units.mul_inv, neg_add_cancel])
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp huc
  have hw_eq : uLift * (-P.c) + w * (p : 𝓞 F) ^ n = 1 := by linear_combination -hw
  have hmul_frob : P.frobRootInt * star P.frobRootInt = ((P.qPow : ℕ) : 𝓞 P.CMField) := by
    apply Subtype.ext
    change P.frobRoot * P.conjHom P.frobRoot = algebraMap F P.CMField (P.qPow : F)
    rw [show P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot from
      AdjoinRoot.liftAlgHom_root _ _ _ _]
    change P.frobRoot * (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot) =
      AdjoinRoot.of P.weilPoly (P.qPow : F)
    linear_combination -P.frobRoot_sq_add
  have hq_mem_J : ((P.qPow : ℕ) : 𝓞 P.CMField) ∈ J := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le P.hn_le_rb
    rw [Ideal.mem_span_singleton, OrdinaryCMParams.qPow, hk, pow_add]
    exact ⟨(p : 𝓞 P.CMField) ^ k, by push_cast; ring⟩
  have hsup : I₁ ⊔ I₂ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : algebraMap (𝓞 F) (𝓞 P.CMField) (uLift * (-P.c) + w * (p : 𝓞 F) ^ n) = 1 := by
      rw [hw_eq, map_one]
    rw [← h1, map_add, map_mul, ← frobRootInt_add_star, mul_add]
    have hm1 : algebraMap (𝓞 F) (𝓞 P.CMField) uLift * P.frobRootInt ∈ I₁ ⊔ I₂ :=
      Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    have hm2 : algebraMap (𝓞 F) (𝓞 P.CMField) uLift * star P.frobRootInt ∈ I₁ ⊔ I₂ :=
      Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    have hm3 : algebraMap (𝓞 F) (𝓞 P.CMField) (w * (p : 𝓞 F) ^ n) ∈ I₁ ⊔ I₂ := by
      rw [map_mul, map_pow, map_natCast]
      exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    exact Ideal.add_mem _ (Ideal.add_mem _ hm1 hm2) hm3
  have hmul : I₁ * I₂ ≤ J := by
    rw [Ideal.mul_le]
    intro x hx y hy
    rcases Ideal.mem_span_pair.mp hx with ⟨a₁, b₁, rfl⟩
    rcases Ideal.mem_span_pair.mp hy with ⟨a₂, b₂, rfl⟩
    have hid : (a₁ * (p : 𝓞 P.CMField) ^ n + b₁ * P.frobRootInt) *
        (a₂ * (p : 𝓞 P.CMField) ^ n + b₂ * star P.frobRootInt) =
        (a₁ * a₂ * (p : 𝓞 P.CMField) ^ n + a₁ * b₂ * star P.frobRootInt +
          b₁ * P.frobRootInt * a₂) * (p : 𝓞 P.CMField) ^ n +
        b₁ * b₂ * (P.frobRootInt * star P.frobRootInt) := by ring
    rw [hid, hmul_frob]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mul_mem_left _ _ hq_mem_J)
  have hker_star : ∀ x, star P.frobRootInt * x ∈ J → x ∈ I₁ := by
    intro x hx
    have h1 : algebraMap (𝓞 F) (𝓞 P.CMField) (uLift * (-P.c) + w * (p : 𝓞 F) ^ n) * x = x := by
      rw [hw_eq, map_one, one_mul]
    rw [← h1, map_add, map_mul, ← frobRootInt_add_star]
    have ha : algebraMap (𝓞 F) (𝓞 P.CMField) uLift * (P.frobRootInt + star P.frobRootInt) * x =
        (algebraMap (𝓞 F) (𝓞 P.CMField) uLift * x) * P.frobRootInt +
        algebraMap (𝓞 F) (𝓞 P.CMField) uLift * (star P.frobRootInt * x) := by ring
    rw [add_mul, ha, map_mul, map_pow, map_natCast]
    have hJ1 : J ≤ I₁ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl)))
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))) (Ideal.mul_mem_left _ _ (hJ1 hx)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))))
  have hval_le_pPow : ∀ α : 𝓞 F,
      (∀ 𝔭 : HeightOneSpectrum (𝓞 F),
        𝔭.intValuation α ≤ 𝔭.intValuation ((p : 𝓞 F) ^ n)) → α ∈ pPowIdeal F p n := by
    intro α hα
    have hp_nz : (p : 𝓞 F) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr P.hp.ne_zero)
    have hspan_ne : pPowIdeal F p n ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp_nz
    rw [← Ideal.span_singleton_le_iff_mem]
    let S := (UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).toFinset
    have hprod : ∏ P ∈ S, P ^ (UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).count P =
        pPowIdeal F p n := by
      have h1 : ∏ P ∈ S, id P ^ (UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).count P =
          ((UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).map id).prod :=
        (Finset.prod_multiset_map_count _ id).symm
      simpa using h1.trans (by simpa using Ideal.prod_normalizedFactors_eq_self hspan_ne)
    have hprime : ∀ P ∈ S, Prime P := fun P hP ↦
      UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    have hinf : S.inf (fun P ↦ P ^ (UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).count P) =
        pPowIdeal F p n := by
      have h1 := IsDedekindDomain.inf_pow_eq_prod_of_prime S (fun P ↦ P)
        (fun P ↦ (UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).count P)
        hprime (fun _ _ _ _ h ↦ h)
      exact h1.trans hprod
    rw [← hinf, Finset.le_inf_iff]
    intro P hP
    have hPp := hprime P hP
    let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
    set k := (UniqueFactorizationMonoid.normalizedFactors (pPowIdeal F p n)).count P
    have hP_le : (p : 𝓞 F) ^ n ∈ 𝔭.asIdeal ^ k := by
      have hle : pPowIdeal F p n ≤ P ^ k := by rw [← hinf]; exact Finset.inf_le hP
      exact (Ideal.span_singleton_le_iff_mem _).mp hle
    have hv_le : 𝔭.intValuation ((p : 𝓞 F) ^ n) ≤ WithZero.exp (-(k : ℤ)) :=
      (𝔭.intValuation_le_pow_iff_mem _ k).mpr hP_le
    exact (Ideal.span_singleton_le_iff_mem _).mpr
      ((𝔭.intValuation_le_pow_iff_mem α k).mp ((hα 𝔭).trans hv_le))
  have hmem_split : ∀ (z : 𝓞 P.CMField) (I_z : Ideal (𝓞 P.CMField)),
      I_z = Ideal.span {(p : 𝓞 P.CMField) ^ n, z} →
      (∀ 𝔭 : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ 𝔭.asIdeal →
        ∃ 𝔓 : HeightOneSpectrum (𝓞 P.CMField),
          Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) 𝔓.asIdeal = 𝔭.asIdeal ∧
          𝔓.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
          𝔓.intValuation z ≤ 𝔓.intValuation ((p : 𝓞 P.CMField) ^ n)) →
      ∀ α : 𝓞 F, algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I_z → α ∈ pPowIdeal F p n := by
    intro z I_z hIz hloc α hα
    refine hval_le_pPow α fun 𝔭 ↦ ?_
    by_cases h𝔭 : (p : 𝓞 F) ∈ 𝔭.asIdeal
    · obtain ⟨𝔓, hcomap, hram, hzval⟩ := hloc 𝔭 h𝔭
      have _ : 𝔓.asIdeal.LiesOver 𝔭.asIdeal := ⟨hcomap.symm⟩
      rw [hIz] at hα
      rcases Ideal.mem_span_pair.mp hα with ⟨a₁, b₁, hab⟩
      have hval_α : 𝔓.intValuation (algebraMap (𝓞 F) (𝓞 P.CMField) α) ≤
          𝔓.intValuation ((p : 𝓞 P.CMField) ^ n) := by
        rw [← hab]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [Valuation.map_mul]; exact mul_le_of_le_one_left' (𝔓.intValuation_le_one _)
        · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (𝔓.intValuation_le_one _)).trans hzval
      have h1 := HeightOneSpectrum.intValuation_liesOver 𝔭 𝔓 α
      have h2 := HeightOneSpectrum.intValuation_liesOver 𝔭 𝔓 ((p : 𝓞 F) ^ n)
      rw [hram, pow_one] at h1 h2
      rw [h1, h2]
      simpa using hval_α
    · have hp_one : 𝔭.intValuation ((p : 𝓞 F) ^ n) = 1 := by
        rw [Valuation.map_pow, HeightOneSpectrum.intValuation_eq_one_iff.mpr h𝔭, one_pow]
      rw [hp_one]; exact 𝔭.intValuation_le_one α
  have hram1 : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ 𝔭.asIdeal →
      ∃ 𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 P.CMField),
        Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) 𝔓₁.asIdeal = 𝔭.asIdeal ∧
        Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) 𝔓₂.asIdeal = 𝔭.asIdeal ∧
        𝔓₁.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ 𝔓₂.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
        P.frobRootInt ∉ 𝔓₁.asIdeal ∧ P.frobRootInt ∈ 𝔓₂.asIdeal := by
    intro 𝔭 h𝔭
    obtain ⟨𝔓₁, 𝔓₂, hne, h1, h2, hp1, hp2⟩ := P.splits_primes_above_p 𝔭 h𝔭
    have _ : 𝔓₁.asIdeal.LiesOver 𝔭.asIdeal := ⟨h1.symm⟩
    have _ : 𝔓₂.asIdeal.LiesOver 𝔭.asIdeal := ⟨h2.symm⟩
    have hfin : (𝔭.asIdeal.primesOver (𝓞 P.CMField)).Finite := by
      rw [← IsDedekindDomain.coe_primesOverFinset 𝔭.ne_bot]; exact Finset.finite_toSet _
    let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 P.CMField)) := hfin.fintype
    have _ : Module.Finite (𝓞 F) (𝓞 P.CMField) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) (𝓞 P.CMField)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭.asIdeal (𝓞 P.CMField)
    have hdeg : P.weilPoly.natDegree = 2 := by unfold OrdinaryCMParams.weilPoly; compute_degree!
    have hfr : Module.finrank (𝓞 F) (𝓞 P.CMField) = 2 := by
      rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 P.CMField) P.CMField,
        (AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
    let q₁ : 𝔭.asIdeal.primesOver (𝓞 P.CMField) := ⟨𝔓₁.asIdeal, 𝔓₁.isPrime, inferInstance⟩
    let q₂ : 𝔭.asIdeal.primesOver (𝓞 P.CMField) := ⟨𝔓₂.asIdeal, 𝔓₂.isPrime, inferInstance⟩
    have hq12 : q₁ ≠ q₂ := fun h ↦ hne (HeightOneSpectrum.ext (congrArg Subtype.val h))
    have hle2 : q₁.val.ramificationIdx (𝓞 F) * q₁.val.inertiaDeg (𝓞 F) +
        q₂.val.ramificationIdx (𝓞 F) * q₂.val.inertiaDeg (𝓞 F) ≤ 2 := by
      calc q₁.val.ramificationIdx (𝓞 F) * q₁.val.inertiaDeg (𝓞 F) +
            q₂.val.ramificationIdx (𝓞 F) * q₂.val.inertiaDeg (𝓞 F)
          = ∑ q ∈ ({q₁, q₂} : Finset (𝔭.asIdeal.primesOver (𝓞 P.CMField))),
              q.val.ramificationIdx (𝓞 F) * q.val.inertiaDeg (𝓞 F) :=
            (Finset.sum_pair (f := fun q : 𝔭.asIdeal.primesOver (𝓞 P.CMField) ↦
              q.val.ramificationIdx (𝓞 F) * q.val.inertiaDeg (𝓞 F)) hq12).symm
        _ ≤ ∑ q : 𝔭.asIdeal.primesOver (𝓞 P.CMField),
              q.val.ramificationIdx (𝓞 F) * q.val.inertiaDeg (𝓞 F) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 := hsum.trans hfr
    have e1 := Ideal.ramificationIdx_pos_of_isDedekindDomain' 𝔓₁.asIdeal 𝔭.ne_bot
    have f1 := Ideal.inertiaDeg_pos 𝔓₁.asIdeal (𝓞 F)
    have e2 := Ideal.ramificationIdx_pos_of_isDedekindDomain' 𝔓₂.asIdeal 𝔭.ne_bot
    have f2 := Ideal.inertiaDeg_pos 𝔓₂.asIdeal (𝓞 F)
    have he1 : 𝔓₁.asIdeal.ramificationIdx (𝓞 F) = 1 := by nlinarith
    have he2 : 𝔓₂.asIdeal.ramificationIdx (𝓞 F) = 1 := by nlinarith
    exact ⟨𝔓₁, 𝔓₂, h1, h2, he1, he2, hp1, hp2⟩
  have hmem1 : ∀ α : 𝓞 F, algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I₁ → α ∈ pPowIdeal F p n := by
    refine hmem_split P.frobRootInt I₁ rfl fun 𝔭 h𝔭 ↦ ?_
    obtain ⟨𝔓₁, 𝔓₂, _, h2, _, he2, _, hp2⟩ := hram1 𝔭 h𝔭
    have hstar : star P.frobRootInt ∉ 𝔓₂.asIdeal := by
      intro hmem
      have hc_mem : algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c) ∈ 𝔓₂.asIdeal := by
        rw [← frobRootInt_add_star]; exact Ideal.add_mem _ hp2 hmem
      have h1_mem : (1 : 𝓞 P.CMField) ∈ 𝔓₂.asIdeal := by
        have h1 : algebraMap (𝓞 F) (𝓞 P.CMField) (uLift * (-P.c) + w * (p : 𝓞 F) ^ n) = 1 := by
          rw [hw_eq, map_one]
        rw [← h1, map_add, map_mul, map_mul, map_pow]
        have hp_mem : algebraMap (𝓞 F) (𝓞 P.CMField) (p : 𝓞 F) ∈ 𝔓₂.asIdeal := by
          rw [← Ideal.mem_comap, h2]; exact h𝔭
        have hn_ne : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one P.hn)
        have hpn_mem : algebraMap (𝓞 F) (𝓞 P.CMField) (p : 𝓞 F) ^ n ∈ 𝔓₂.asIdeal :=
          Ideal.pow_le_self hn_ne (Ideal.pow_mem_pow hp_mem n)
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hc_mem) (Ideal.mul_mem_left _ _ hpn_mem)
      exact 𝔓₂.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
    have hval_star : 𝔓₂.intValuation (star P.frobRootInt) = 1 :=
      HeightOneSpectrum.intValuation_eq_one_iff.mpr hstar
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hq_mem_J
    have hval_frob : 𝔓₂.intValuation P.frobRootInt ≤ 𝔓₂.intValuation ((p : 𝓞 P.CMField) ^ n) := by
      calc 𝔓₂.intValuation P.frobRootInt
          = 𝔓₂.intValuation (P.frobRootInt * star P.frobRootInt) := by
            rw [Valuation.map_mul, hval_star, mul_one]
        _ = 𝔓₂.intValuation ((p : 𝓞 P.CMField) ^ n * c) := by rw [hmul_frob, hc]
        _ ≤ 𝔓₂.intValuation ((p : 𝓞 P.CMField) ^ n) := by
            rw [Valuation.map_mul]; exact mul_le_of_le_one_right' (𝔓₂.intValuation_le_one _)
    exact ⟨𝔓₂, h2, he2, hval_frob⟩
  have hmem2 : ∀ α : 𝓞 F, algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I₂ → α ∈ pPowIdeal F p n := by
    refine hmem_split (star P.frobRootInt) I₂ rfl fun 𝔭 h𝔭 ↦ ?_
    obtain ⟨𝔓₁, 𝔓₂, h1, _, he1, _, hp1, _⟩ := hram1 𝔭 h𝔭
    have hval_frob : 𝔓₁.intValuation P.frobRootInt = 1 :=
      HeightOneSpectrum.intValuation_eq_one_iff.mpr hp1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hq_mem_J
    have hval_star : 𝔓₁.intValuation (star P.frobRootInt) ≤ 𝔓₁.intValuation ((p : 𝓞 P.CMField) ^ n) := by
      calc 𝔓₁.intValuation (star P.frobRootInt)
          = 𝔓₁.intValuation (P.frobRootInt * star P.frobRootInt) := by
            rw [Valuation.map_mul, hval_frob, one_mul]
        _ = 𝔓₁.intValuation ((p : 𝓞 P.CMField) ^ n * c) := by rw [hmul_frob, hc]
        _ ≤ 𝔓₁.intValuation ((p : 𝓞 P.CMField) ^ n) := by
            rw [Valuation.map_mul]; exact mul_le_of_le_one_right' (𝔓₁.intValuation_le_one _)
    exact ⟨𝔓₁, h1, he1, hval_star⟩
  have hsurj2 : ∀ x : 𝓞 P.CMField, ∃ α : 𝓞 F, x - algebraMap (𝓞 F) (𝓞 P.CMField) α ∈ I₂ := by
    let f₁ : 𝓞 F ⧸ pPowIdeal F p n →+* 𝓞 P.CMField ⧸ I₁ :=
      Ideal.Quotient.lift (pPowIdeal F p n) ((Ideal.Quotient.mk I₁).comp (algebraMap (𝓞 F) (𝓞 P.CMField)))
        fun α hα ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
          obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hα
          rw [map_mul, map_pow, map_natCast]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    let f₂ : 𝓞 F ⧸ pPowIdeal F p n →+* 𝓞 P.CMField ⧸ I₂ :=
      Ideal.Quotient.lift (pPowIdeal F p n) ((Ideal.Quotient.mk I₂).comp (algebraMap (𝓞 F) (𝓞 P.CMField)))
        fun α hα ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (by
          obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hα
          rw [map_mul, map_pow, map_natCast]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    have hf1_inj : Function.Injective f₁ := (injective_iff_map_eq_zero f₁).mpr fun q hq ↦ by
      obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem1 α (Ideal.Quotient.eq_zero_iff_mem.mp hq))
    have hf2_inj : Function.Injective f₂ := (injective_iff_map_eq_zero f₂).mpr fun q hq ↦ by
      obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem2 α (Ideal.Quotient.eq_zero_iff_mem.mp hq))
    have hpn_pos : 0 < p ^ n := pow_pos P.hp.pos n
    obtain ⟨hfinF, hcardF⟩ := card_quot_natCast_span (R := 𝓞 F) (p ^ n) hpn_pos
    obtain ⟨hfinK, hcardK⟩ := card_quot_natCast_span (R := 𝓞 P.CMField) (p ^ n) hpn_pos
    have hJ1 : J ≤ I₁ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl)))
    have hJ2 : J ≤ I₂ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl)))
    have _ : Finite (𝓞 P.CMField ⧸ J) := by simpa [J, Nat.cast_pow] using hfinK
    have hfin1 : Finite (𝓞 P.CMField ⧸ I₁) :=
      Finite.of_surjective _ (Ideal.Quotient.factor_surjective hJ1)
    have hfin2 : Finite (𝓞 P.CMField ⧸ I₂) :=
      Finite.of_surjective _ (Ideal.Quotient.factor_surjective hJ2)
    have hinf_eq : I₁ ⊓ I₂ = J := by
      refine le_antisymm ?_ (le_inf hJ1 hJ2)
      have h1 : (I₁ ⊓ I₂) ≤ I₁ * I₂ := by
        calc I₁ ⊓ I₂ = (I₁ ⊓ I₂) * ⊤ := (Ideal.mul_top _).symm
          _ = (I₁ ⊓ I₂) * (I₁ ⊔ I₂) := by rw [hsup]
          _ = (I₁ ⊓ I₂) * I₁ + (I₁ ⊓ I₂) * I₂ := Ideal.mul_sup _ _ _
          _ ≤ I₂ * I₁ + I₁ * I₂ := sup_le_sup (mul_mono_left inf_le_right) (mul_mono_left inf_le_left)
          _ = I₁ * I₂ := by rw [mul_comm I₂ I₁, Submodule.add_eq_sup, sup_idem]
      exact h1.trans hmul
    have hinf_bool : (⨅ b : Bool, cond b I₁ I₂) = J := by
      rw [iInf_bool_eq]; simpa using hinf_eq
    let crt := (Ideal.quotEquivOfEq hinf_bool.symm).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun b : Bool ↦ cond b I₁ I₂) (fun i j hij ↦ by
        cases i <;> cases j <;> simp_all [Ideal.isCoprime_iff_sup_eq, sup_comm]))
    have hcard_prod : Nat.card (𝓞 P.CMField ⧸ J) =
        Nat.card (𝓞 P.CMField ⧸ I₁) * Nat.card (𝓞 P.CMField ⧸ I₂) := by
      rw [Nat.card_congr crt.toEquiv, Nat.card_pi, Fintype.prod_bool]; rfl
    have hK_eq : Module.finrank ℤ (𝓞 P.CMField) = 2 * Module.finrank ℤ (𝓞 F) := by
      have hdeg : P.weilPoly.natDegree = 2 := by unfold OrdinaryCMParams.weilPoly; compute_degree!
      rw [NumberField.RingOfIntegers.rank, NumberField.RingOfIntegers.rank,
        ← Module.finrank_mul_finrank ℚ F P.CMField,
        (AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        hdeg, mul_comm]
    have hle1 : Nat.card (𝓞 F ⧸ pPowIdeal F p n) ≤ Nat.card (𝓞 P.CMField ⧸ I₁) :=
      Nat.card_le_card_of_injective f₁ hf1_inj
    have hle2 : Nat.card (𝓞 F ⧸ pPowIdeal F p n) ≤ Nat.card (𝓞 P.CMField ⧸ I₂) :=
      Nat.card_le_card_of_injective f₂ hf2_inj
    have _ : Finite (𝓞 F ⧸ pPowIdeal F p n) := by simpa [pPowIdeal, Nat.cast_pow] using hfinF
    have hcardF' : Nat.card (𝓞 F ⧸ pPowIdeal F p n) = (p ^ n) ^ Module.finrank ℤ (𝓞 F) := by
      simpa [pPowIdeal, Nat.cast_pow] using hcardF
    have hcardK' : Nat.card (𝓞 P.CMField ⧸ J) = (p ^ n) ^ Module.finrank ℤ (𝓞 P.CMField) := by
      simpa [J, Nat.cast_pow] using hcardK
    have hN_pos : 0 < Nat.card (𝓞 F ⧸ pPowIdeal F p n) := Nat.card_pos
    have hsq : Nat.card (𝓞 P.CMField ⧸ J) =
        Nat.card (𝓞 F ⧸ pPowIdeal F p n) * Nat.card (𝓞 F ⧸ pPowIdeal F p n) := by
      rw [hcardK', hK_eq, mul_comm 2, pow_mul, sq, hcardF']
    have hcard2_eq : Nat.card (𝓞 P.CMField ⧸ I₂) = Nat.card (𝓞 F ⧸ pPowIdeal F p n) := by
      nlinarith
    have hf2_surj : Function.Surjective f₂ :=
      (hf2_inj.bijective_of_nat_card_le hcard2_eq.le).2
    intro x
    obtain ⟨q, hq⟩ := hf2_surj (Ideal.Quotient.mk I₂ x)
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨α, Ideal.Quotient.eq.mp hq.symm⟩
  exact ⟨hsup, hmul, hker_star, hmem1, hmem2, hsurj2⟩

end Lib.HilbertModularForms.Geometry.Igusa
