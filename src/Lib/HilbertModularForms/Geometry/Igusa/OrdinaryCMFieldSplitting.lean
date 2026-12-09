module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMField
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Hensel Splitting at Primes Above `p` for Ordinary CM Fields

Proves that for every prime `𝔭 ∣ p` of `F` (including `p = 2` and `p ∣ d_F`), the Weil polynomial
`X^2 + c X + q^b` has a unit root `α ≡ -c (mod p^n)` in `𝔭.adicCompletionIntegers F`, and
therefore `𝔭` splits completely in `K = F[X]/(X^2 + c X + q^b)` into two distinct conjugate
primes `𝔓₁ ≠ 𝔓₂` with `π ∉ 𝔓₁` and `π ∈ 𝔓₂`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial Ideal IsDedekindDomain
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

omit [IsTotallyReal F] in
private lemma isUnit_adic_iff (𝔭 : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    IsUnit (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) x) ↔ x ∉ 𝔭.asIdeal := by
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
  erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]

/-- Hensel splitting at every `𝔭 ∣ p` of `F`: in `𝔭.adicCompletionIntegers F`, `X^2 + c X + q^b`
has a unit root `α ≡ -c (mod p^n)` (uniformly for `p = 2` and `p ∣ d_F`). -/
theorem OrdinaryCMParams.exists_hensel_unit_root (P : OrdinaryCMParams F p r m n a u)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : (p : 𝓞 F) ∈ 𝔭.asIdeal) :
    ∃ α : 𝔭.adicCompletionIntegers F,
      (P.weilPolyInt.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F))).IsRoot α ∧
      IsUnit α ∧
      α + algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) P.c ∈
        Ideal.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)) (pPowIdeal F p n) := by
  let R := 𝔭.adicCompletionIntegers F; let Lv := 𝔭.adicCompletion F; let φ : 𝓞 F →+* R := algebraMap (𝓞 F) R
  let cL : Lv := (φ P.c : R); let qL : Lv := (φ (P.qPow : 𝓞 F) : R); let pL : Lv := (φ (p : 𝓞 F) : R)
  have hc_notMem : P.c ∉ 𝔭.asIdeal := fun hc ↦ by
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (-((u : 𝓞 F ⧸ pPowIdeal F p n) : _))
    have hmem : P.c * v - 1 ∈ pPowIdeal F p n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, P.c_mod_pPow, hv]; simp
    have hle : pPowIdeal F p n ≤ 𝔭.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.pow_le_self (Nat.ne_of_gt P.hn) (Ideal.pow_mem_pow h𝔭 n)))
    exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
      simpa using 𝔭.asIdeal.sub_mem (𝔭.asIdeal.mul_mem_right v hc) (hle hmem))
  have hc_val : Valued.v cL = 1 := by
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
    rwa [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  have hp0 : pL ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 F) Lv) (FaithfulSMul.algebraMap_injective _ _)).mpr
    (Nat.cast_ne_zero.mpr P.hp.ne_zero)
  have hp_lt : Valued.v pL < 1 := by
    erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
    rwa [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hp_exp : Valued.v pL ≤ WithZero.exp (-1 : ℤ) := by
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff (Valued.v (R := Lv))).mpr hp0)
    rw [← hk] at hp_lt ⊢
    have hk0 : Multiplicative.toAdd k < 0 := WithZero.exp_lt_exp.mp (hp_lt.trans_eq WithZero.exp_zero.symm)
    exact WithZero.exp_le_exp.mpr (show Multiplicative.toAdd k ≤ (-1 : ℤ) by omega)
  have hpow_le : ∀ k : ℕ, Valued.v pL ^ k ≤ WithZero.exp (-(k : ℤ)) := fun k ↦ by
    simpa [← WithZero.exp_nsmul] using pow_le_pow_left' hp_exp k
  let seq : ℕ → Lv := Nat.rec (-cL) fun _ y ↦ y - (y ^ 2 + cL * y + qL) / (2 * y + cL)
  have h2c_eq : ∀ y : Lv, Valued.v (y + cL) ≤ Valued.v pL → Valued.v (2 * y + cL) = 1 := fun y hy ↦ by
    have hlt : Valued.v (2 * (y + cL)) < Valued.v (-cL) := by
      rw [Valuation.map_neg, hc_val, map_mul]
      exact ((mul_le_of_le_one_left bot_le ((2 : R).2)).trans hy).trans_lt hp_lt
    rw [show 2 * y + cL = 2 * (y + cL) + -cL by ring,
      Valuation.map_add_eq_of_lt_right _ hlt, Valuation.map_neg, hc_val]
  have hseq : ∀ k, Valued.v (seq k + cL) ≤ Valued.v pL ∧ Valued.v (seq k ^ 2 + cL * seq k + qL) ≤ Valued.v pL ^ (k + 1) := by
    intro k; induction k with
    | zero =>
      refine ⟨by simp [seq], ?_⟩
      have hq : qL = pL ^ (r * P.b) := by simp [qL, pL, φ, OrdinaryCMParams.qPow]
      change Valued.v ((-cL) ^ 2 + cL * -cL + qL) ≤ _
      rw [show (-cL) ^ 2 + cL * -cL + qL = qL by ring, hq, map_pow]
      exact pow_le_pow_right_of_le_one' hp_lt.le (lt_of_lt_of_le P.hn P.hn_le_rb)
    | succ k ih =>
      have h2c : Valued.v (2 * seq k + cL) = 1 := h2c_eq (seq k) ih.1
      have h2c0 : 2 * seq k + cL ≠ 0 := fun h ↦ by simp [h] at h2c
      let δ := (seq k ^ 2 + cL * seq k + qL) / (2 * seq k + cL)
      have hδ : Valued.v δ ≤ Valued.v pL ^ (k + 1) := by rw [map_div₀, h2c, div_one]; exact ih.2
      have hδ1 : Valued.v δ ≤ Valued.v pL := hδ.trans (pow_le_of_le_one bot_le hp_lt.le (Nat.succ_ne_zero _))
      have hstep : seq (k + 1) = seq k - δ := rfl
      refine ⟨?_, ?_⟩
      · rw [hstep, show seq k - δ + cL = (seq k + cL) - δ by ring]
        exact (Valuation.map_sub _ _ _).trans (max_le ih.1 hδ1)
      · have hmul_δ : (2 * seq k + cL) * δ = seq k ^ 2 + cL * seq k + qL := mul_div_cancel₀ _ h2c0
        have hsq : seq (k + 1) ^ 2 + cL * seq (k + 1) + qL = δ ^ 2 := by
          rw [hstep]; linear_combination -hmul_δ
        rw [hsq, map_pow]
        exact (pow_le_pow_left' hδ 2).trans (by
          simpa [← pow_mul] using pow_le_pow_right_of_le_one' hp_lt.le (show k + 2 ≤ (k + 1) * 2 by omega))
  have hcauchy : Cauchy (Filter.map seq Filter.atTop) := by
    have hdiff : ∀ k, Valued.v (seq (k + 1) - seq k) ≤ Valued.v pL ^ (k + 1) := fun k ↦ by
      have h2c : Valued.v (2 * seq k + cL) = 1 := h2c_eq (seq k) (hseq k).1
      rw [show seq (k + 1) - seq k = -((seq k ^ 2 + cL * seq k + qL) / (2 * seq k + cL)) by
        change (seq k - _) - seq k = _; ring, Valuation.map_neg, map_div₀, h2c, div_one]
      exact (hseq k).2
    have hdist : ∀ m d, Valued.v (seq (m + d) - seq m) ≤ WithZero.exp (-(m + 1 : ℤ)) := fun m d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← add_assoc m d 1,
          show seq (m + d + 1) - seq m = (seq (m + d + 1) - seq (m + d)) + (seq (m + d) - seq m) by ring]
        exact (Valuation.map_add _ _ _).trans (max_le ((hdiff _).trans ((hpow_le _).trans
          (WithZero.exp_le_exp.mpr (by omega)))) ih)
    rw [Valued.cauchy_iff]
    refine ⟨Filter.map_neBot, fun γ ↦ ?_⟩
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp
      ((MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (f := (Valued.v (R := Lv)).toMonoidWithZeroHom)).injective.ne γ.ne_zero)
    let N : ℕ := (-Multiplicative.toAdd k).toNat + 1
    refine ⟨seq '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    rw [Valuation.restrict_lt_iff_lt_embedding, ← hk, show seq n - seq m = (seq n - seq N) - (seq m - seq N) by ring]
    obtain ⟨dn, rfl⟩ := Nat.exists_eq_add_of_le hn; obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact ((Valuation.map_sub _ _ _).trans (max_le (hdist N dn) (hdist N dm))).trans_lt
      (WithZero.exp_lt_exp.mpr (by change -(N + 1 : ℤ) < Multiplicative.toAdd k; omega))
  obtain ⟨αL, hαL⟩ := CompleteSpace.complete hcauchy
  have hseqR : ∀ k, seq k ∈ R := fun k ↦ by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, show seq k = (seq k + cL) - cL by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le ((hseq k).1.trans hp_lt.le) hc_val.le)
  have hαR : αL ∈ R := (Valued.isClosed_valuationSubring Lv).mem_of_tendsto hαL (Filter.Eventually.of_forall hseqR)
  let α : R := ⟨αL, hαR⟩
  have hα_close : Valued.v (αL + cL) ≤ Valued.v pL := by
    have hlim := (Valued.isClosed_closedBall Lv _).mem_of_tendsto (Filter.Tendsto.add hαL tendsto_const_nhds)
      (Filter.Eventually.of_forall fun k ↦ by
        change Valued.v.restrict (seq k + cL) ≤ Valued.v.restrict pL
        rw [Valuation.restrict_le_iff]; exact (hseq k).1)
    change Valued.v.restrict (αL + cL) ≤ Valued.v.restrict pL at hlim; rwa [Valuation.restrict_le_iff] at hlim
  have hα_unit : IsUnit α := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change Valued.v αL = 1
    rw [show αL = (αL + cL) + -cL by ring,
      Valuation.map_add_eq_of_lt_right _ (hα_close.trans_lt (by rwa [Valuation.map_neg, hc_val])),
      Valuation.map_neg, hc_val]
  have hα_zero : αL ^ 2 + cL * αL + qL = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff (Valued.v (R := Lv))).mpr hne)
    let M : ℕ := (-Multiplicative.toAdd k).toNat + 1
    have htend : Filter.Tendsto (fun j ↦ seq j ^ 2 + cL * seq j + qL) Filter.atTop (nhds (αL ^ 2 + cL * αL + qL)) :=
      ((Filter.Tendsto.pow hαL 2).add (tendsto_const_nhds.mul hαL)).add tendsto_const_nhds
    have hlim := (Valued.isClosed_closedBall Lv _).mem_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨M, fun j hj ↦ by
        change Valued.v.restrict (seq j ^ 2 + cL * seq j + qL) ≤ Valued.v.restrict (pL ^ (M + 1))
        rw [Valuation.restrict_le_iff, map_pow]
        exact (hseq j).2.trans (pow_le_pow_right_of_le_one' hp_lt.le (by omega))⟩)
    change Valued.v.restrict (αL ^ 2 + cL * αL + qL) ≤ Valued.v.restrict (pL ^ (M + 1)) at hlim
    rw [Valuation.restrict_le_iff, map_pow, ← hk] at hlim
    have hle := hlim.trans (hpow_le (M + 1))
    change WithZero.exp (Multiplicative.toAdd k) ≤ _ at hle; rw [WithZero.exp_le_exp] at hle
    change Multiplicative.toAdd k ≤ -((M + 1 : ℕ) : ℤ) at hle; omega
  have hα_root : (P.weilPolyInt.map φ).IsRoot α := by
    rw [IsRoot.def, eval_map, OrdinaryCMParams.weilPolyInt]
    simp only [eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]
    apply Subtype.ext; push_cast; exact hα_zero
  have hq_mem_pPow : (P.qPow : 𝓞 F) ∈ pPowIdeal F p n := by
    rw [pPowIdeal, Ideal.mem_span_singleton, OrdinaryCMParams.qPow]; push_cast; exact pow_dvd_pow (p : 𝓞 F) P.hn_le_rb
  have hmul : α * (α + φ P.c) = -φ (P.qPow : 𝓞 F) := by
    have h0 : α ^ 2 + φ P.c * α + φ (P.qPow : 𝓞 F) = 0 := by
      simpa [IsRoot.def, OrdinaryCMParams.weilPolyInt] using hα_root
    linear_combination h0
  refine ⟨α, hα_root, hα_unit, ?_⟩
  have hcong : α + φ P.c = -((hα_unit.unit⁻¹ : Rˣ) : R) * φ (P.qPow : 𝓞 F) := by
    simpa [← mul_assoc] using congrArg (((hα_unit.unit⁻¹ : Rˣ) : R) * ·) hmul
  rw [hcong]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ hq_mem_pPow)

/-- Every prime `𝔭 ∣ p` of `𝓞 F` splits completely in `K` into two distinct conjugate primes
`𝔓₁ ≠ 𝔓₂` of `𝓞 K`, with `π ∉ 𝔓₁` (unit) and `π ∈ 𝔓₂` (non-unit). -/
theorem OrdinaryCMParams.splits_primes_above_p (P : OrdinaryCMParams F p r m n a u)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : (p : 𝓞 F) ∈ 𝔭.asIdeal) :
    ∃ (𝔓₁ 𝔓₂ : HeightOneSpectrum (𝓞 P.CMField)),
      𝔓₁ ≠ 𝔓₂ ∧
      Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) 𝔓₁.asIdeal = 𝔭.asIdeal ∧
      Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) 𝔓₂.asIdeal = 𝔭.asIdeal ∧
      P.frobRootInt ∉ 𝔓₁.asIdeal ∧
      P.frobRootInt ∈ 𝔓₂.asIdeal := by
  let R := 𝔭.adicCompletionIntegers F; let Lv := 𝔭.adicCompletion F
  obtain ⟨α, hα_root, hα_unit, _⟩ := P.exists_hensel_unit_root 𝔭 h𝔭
  have hα_eval : aeval (α : Lv) P.weilPoly = 0 := by
    have h1 := congrArg (algebraMap R Lv) hα_root
    simp only [eval_map, OrdinaryCMParams.weilPolyInt, eval₂_add, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_C, map_add, map_mul, map_pow, map_natCast, map_zero] at h1
    have h2 : (algebraMap R Lv) ((algebraMap (𝓞 F) R) P.c) = algebraMap F Lv (P.c : F) := rfl
    have h3 : (algebraMap R Lv) α = (α : Lv) := rfl
    rw [h2, h3] at h1; simpa [OrdinaryCMParams.weilPoly] using h1
  let ψ : P.CMField →ₐ[F] Lv := AdjoinRoot.liftAlgHom P.weilPoly (Algebra.ofId F Lv) (α : Lv) hα_eval
  have hψ_mem : ∀ x : 𝓞 P.CMField, ∃ y : R, algebraMap R Lv y = ψ (x : P.CMField) := fun x ↦ by
    obtain ⟨q, hq, hqe⟩ := x.2
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨q.map (algebraMap ℤ R), hq.map _, ?_⟩
    have h1 := congrArg ψ.toRingHom hqe; rw [map_zero, hom_eval₂] at h1
    rwa [eval₂_map, Subsingleton.elim ((algebraMap R Lv).comp (algebraMap ℤ R)) (ψ.toRingHom.comp _)]
  have inj := FaithfulSMul.algebraMap_injective R Lv
  let ψ₀ : 𝓞 P.CMField →+* R :=
    { toFun := fun x ↦ (hψ_mem x).choose
      map_one' := inj (by change algebraMap R Lv (hψ_mem 1).choose = _; rw [(hψ_mem 1).choose_spec]; simp)
      map_mul' := fun x y ↦ inj (by
        change algebraMap R Lv (hψ_mem (x * y)).choose = algebraMap R Lv ((hψ_mem x).choose * (hψ_mem y).choose)
        rw [(hψ_mem (x * y)).choose_spec, map_mul, (hψ_mem x).choose_spec, (hψ_mem y).choose_spec]
        exact map_mul ψ (x : P.CMField) (y : P.CMField))
      map_zero' := inj (by change algebraMap R Lv (hψ_mem 0).choose = _; rw [(hψ_mem 0).choose_spec]; simp)
      map_add' := fun x y ↦ inj (by
        change algebraMap R Lv (hψ_mem (x + y)).choose = algebraMap R Lv ((hψ_mem x).choose + (hψ_mem y).choose)
        rw [(hψ_mem (x + y)).choose_spec, map_add, (hψ_mem x).choose_spec, (hψ_mem y).choose_spec]
        exact map_add ψ (x : P.CMField) (y : P.CMField)) }
  have hψ₀_base : ∀ r : 𝓞 F, ψ₀ (algebraMap (𝓞 F) (𝓞 P.CMField) r) = algebraMap (𝓞 F) R r := fun r ↦
    inj (by
      change algebraMap R Lv (hψ_mem _).choose = _; rw [(hψ_mem _).choose_spec]
      change ψ (algebraMap F P.CMField (algebraMap (𝓞 F) F r)) = _; rw [ψ.commutes]; rfl)
  have ne_bot : ∀ I : Ideal (𝓞 P.CMField),
      Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) I = 𝔭.asIdeal → I ≠ ⊥ := fun I hI h ↦
    𝔭.ne_bot (by rw [← hI, h, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)])
  let I₁ : Ideal (𝓞 P.CMField) := Ideal.comap ψ₀ (IsLocalRing.maximalIdeal R)
  have hI₁_comap : Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) I₁ = 𝔭.asIdeal := by
    ext r; simp only [I₁, Ideal.mem_comap, hψ₀_base, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (isUnit_adic_iff 𝔭 r).not_left
  let 𝔓₁ : HeightOneSpectrum (𝓞 P.CMField) := ⟨I₁, Ideal.IsPrime.comap ψ₀, ne_bot I₁ hI₁_comap⟩
  let σ : 𝓞 P.CMField →+* 𝓞 P.CMField :=
    { toFun := star, map_one' := star_one _, map_mul' := fun x y ↦ by rw [star_mul, mul_comm],
      map_zero' := star_zero _, map_add' := fun x y ↦ star_add x y }
  let I₂ : Ideal (𝓞 P.CMField) := Ideal.comap σ 𝔓₁.asIdeal
  have hI₂_comap : Ideal.comap (algebraMap (𝓞 F) (𝓞 P.CMField)) I₂ = 𝔭.asIdeal := by
    rw [← hI₁_comap]; ext r
    have hσr : σ (algebraMap (𝓞 F) (𝓞 P.CMField) r) = algebraMap (𝓞 F) (𝓞 P.CMField) r :=
      Subtype.ext (P.conjHom.commutes (r : F))
    simp [I₂, 𝔓₁, Ideal.mem_comap, hσr]
  let 𝔓₂ : HeightOneSpectrum (𝓞 P.CMField) := ⟨I₂, Ideal.IsPrime.comap σ, ne_bot I₂ hI₂_comap⟩
  have hπ_not : P.frobRootInt ∉ 𝔓₁.asIdeal := by
    change ψ₀ P.frobRootInt ∉ IsLocalRing.maximalIdeal R
    rw [show ψ₀ P.frobRootInt = α from inj (by
      change algebraMap R Lv (hψ_mem P.frobRootInt).choose = _
      rw [(hψ_mem P.frobRootInt).choose_spec]; exact AdjoinRoot.liftAlgHom_root ..)]
    exact IsLocalRing.notMem_maximalIdeal.mpr hα_unit
  have hπ_mul : P.frobRootInt * star P.frobRootInt = algebraMap (𝓞 F) (𝓞 P.CMField) (P.qPow : 𝓞 F) := by
    apply Subtype.ext
    have h1 : P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot := AdjoinRoot.liftAlgHom_root ..
    change (P.frobRoot * P.conjHom P.frobRoot : P.CMField) = AdjoinRoot.of P.weilPoly (P.qPow : F)
    rw [h1]; linear_combination -P.frobRoot_sq_add
  have hπ_mem : P.frobRootInt ∈ 𝔓₂.asIdeal := by
    change star P.frobRootInt ∈ 𝔓₁.asIdeal
    have hq : algebraMap (𝓞 F) (𝓞 P.CMField) (P.qPow : 𝓞 F) ∈ 𝔓₁.asIdeal := by
      rw [← Ideal.mem_comap, hI₁_comap, OrdinaryCMParams.qPow, Nat.cast_pow]
      exact Ideal.pow_le_self (Nat.ne_of_gt (lt_of_lt_of_le P.hn P.hn_le_rb)) (Ideal.pow_mem_pow h𝔭 _)
    exact (𝔓₁.isPrime.mem_or_mem (hπ_mul ▸ hq)).resolve_left hπ_not
  exact ⟨𝔓₁, 𝔓₂, fun h ↦ hπ_not (h ▸ hπ_mem), hI₁_comap, hI₂_comap, hπ_not, hπ_mem⟩

end Lib.HilbertModularForms.Geometry.Igusa
