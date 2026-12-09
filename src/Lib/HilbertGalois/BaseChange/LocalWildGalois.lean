module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Galois / ultrametric contraction helpers for wild local orbital matching

Provides:
1. `twisted_unipotent_bijective`: ultrametric contraction bijection `y ↦ μ₁ σ(y) - μ₂ y` on `𝓞_w`.
2. `exists_diag_twisted_conj_of_split_norm`: diagonalization of any `δ` whose twisted norm is
   regular split `diag(μ₁, μ₂)` with `μ₁, μ₂ ∈ range (localNormAt hw)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildGalois

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- **Ultrametric contraction bijection**: for `v_w(μ₁) < 1`, `v_w(μ₂) = 1`, and valuation-preserving
`σ_loc`, `y ↦ μ₁ * σ_loc y - μ₂ * y` is bijective on `New.LocInt w` (works at wild `p = ℓ = 2`!). -/
theorem twisted_unipotent_bijective {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w)
    (hσ_val : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z)
    {μ₁ μ₂ : New.LocField w} (hμ₁ : Valued.v μ₁ < 1) (hμ₂ : Valued.v μ₂ = 1) :
    Function.Bijective (fun y : New.LocInt w ↦
      (⟨μ₁ * σ_loc y.val - μ₂ * y.val, by
        rw [New.mem_LocInt]
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [Valuation.map_mul, hσ_val]
          exact (mul_le_of_le_one_right' (New.mem_LocInt.mp y.prop)).trans hμ₁.le
        · rw [Valuation.map_mul, hμ₂, one_mul]; exact New.mem_LocInt.mp y.prop⟩ : New.LocInt w)) := by
  constructor
  · intro y₁ y₂ hy
    have hdiff : μ₁ * σ_loc (y₁.val - y₂.val) = μ₂ * (y₁.val - y₂.val) := by
      have h0 : μ₁ * σ_loc y₁.val - μ₂ * y₁.val = μ₁ * σ_loc y₂.val - μ₂ * y₂.val :=
        congrArg Subtype.val hy
      rw [map_sub]
      linear_combination h0
    by_contra hne
    have hz_ne : y₁.val - y₂.val ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
    have hv_ne : Valued.v (y₁.val - y₂.val) ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hz_ne
    have hv_eq := congrArg Valued.v hdiff
    rw [Valuation.map_mul, hσ_val, Valuation.map_mul, hμ₂, one_mul] at hv_eq
    have hμ₁_eq : Valued.v μ₁ = 1 := by
      simpa using mul_right_cancel₀ hv_ne (hv_eq.trans (one_mul _).symm)
    exact hμ₁.ne hμ₁_eq
  · intro b
    have hμ₂_ne : μ₂ ≠ 0 := fun h ↦ by simp [h] at hμ₂
    have hμ₂_inv : Valued.v μ₂⁻¹ = 1 := by rw [map_inv₀, hμ₂, inv_one]
    have hq_ne : (w.q : NNReal) ≠ 0 := by exact_mod_cast w.q_ne_zero
    have hq_gt : (1 : NNReal) < w.q := by exact_mod_cast w.one_lt_q
    set s : Set (New.LocField w) := {y | Valued.v y ≤ 1}
    have hs_eq : s = Metric.closedBall (0 : New.LocField w) 1 := by
      ext y
      simp only [s, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        NumberField.FinitePlace.norm_def]
      rw [show (1 : ℝ) = ((WithZeroMulInt.toNNReal hq_ne (1 : WithZero (Multiplicative ℤ)) : NNReal) : ℝ) by simp,
        NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono hq_gt).le_iff_le]
    have hs_complete : IsComplete s := (hs_eq ▸ Metric.isClosed_closedBall).isComplete
    let f : New.LocField w → New.LocField w := fun y ↦ μ₂⁻¹ * (μ₁ * σ_loc y - b.val)
    have hsf : Set.MapsTo f s s := fun y hy ↦ by
      change Valued.v (μ₂⁻¹ * (μ₁ * σ_loc y - b.val)) ≤ 1
      rw [Valuation.map_mul, hμ₂_inv, one_mul]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ (New.mem_LocInt.mp b.prop))
      rw [Valuation.map_mul, hσ_val]
      exact (mul_le_of_le_one_right' hy).trans hμ₁.le
    let K : NNReal := (w.q : NNReal)⁻¹
    have hK_lt : K < 1 := inv_lt_one_of_one_lt₀ hq_gt
    have hμ₁_norm : ‖μ₁‖ ≤ (K : ℝ) := by
      rw [NumberField.FinitePlace.norm_def]
      rcases eq_or_ne (Valued.v μ₁) 0 with h0 | hne
      · simp [h0]
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne
        have hk_lt : k < Multiplicative.ofAdd (0 : ℤ) := by
          rw [← WithZero.coe_lt_coe, hk]
          exact hμ₁
        have hk_le : (k : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) :=
          WithZero.coe_le_coe.mpr (Int.le_sub_one_of_lt hk_lt)
        have hnn : WithZeroMulInt.toNNReal hq_ne (Valued.v μ₁) ≤ K := by
          rw [← hk]
          refine (WithZeroMulInt.toNNReal_strictMono hq_gt).monotone hk_le |>.trans_eq ?_
          rw [WithZeroMulInt.toNNReal_neg_apply hq_ne (by simp)]
          simp [K]
        exact NNReal.coe_le_coe.mpr hnn
    have hf_lip : ContractingWith K (hsf.restrict f s s) := by
      refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun ⟨y₁, _⟩ ⟨y₂, _⟩ ↦ ?_⟩
      change ‖f y₁ - f y₂‖ ≤ (K : ℝ) * ‖y₁ - y₂‖
      have hdiff : f y₁ - f y₂ = μ₂⁻¹ * μ₁ * σ_loc (y₁ - y₂) := by
        dsimp only [f]; rw [map_sub]; ring
      have hμ₂_norm : ‖μ₂⁻¹‖ = 1 := by
        rw [NumberField.FinitePlace.norm_def, hμ₂_inv, map_one, NNReal.coe_one]
      have hσ_norm : ‖σ_loc (y₁ - y₂)‖ = ‖y₁ - y₂‖ := by
        rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def, hσ_val]
      rw [hdiff, norm_mul, norm_mul, hμ₂_norm, one_mul, hσ_norm]
      exact mul_le_mul_of_nonneg_right hμ₁_norm (norm_nonneg _)
    obtain ⟨y, hy_mem, hy_fix, _, _⟩ :=
      hf_lip.exists_fixedPoint' hs_complete hsf (x := (0 : New.LocField w)) (by simp [s])
        (edist_ne_top _ _)
    refine ⟨⟨y, New.mem_LocInt.mpr hy_mem⟩, Subtype.ext ?_⟩
    change μ₁ * σ_loc y - μ₂ * y = b.val
    have hy_fix' : μ₂⁻¹ * (μ₁ * σ_loc y - b.val) = y := hy_fix
    have hmul := congrArg (fun t ↦ μ₂ * t) hy_fix'
    rw [← mul_assoc, mul_inv_cancel₀ hμ₂_ne, one_mul] at hmul
    linear_combination hmul

private lemma isGalois_of_orderOf_eq_finrank {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    IsGalois F L := by
  have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
  let H : Subgroup (L ≃ₐ[F] L) := Subgroup.zpowers σ
  have hcard : Nat.card H = p := by rw [Nat.card_zpowers, hσ_ord]
  have hfin_H : Module.finrank (IntermediateField.fixedField H) L = p := by
    rw [IntermediateField.finrank_fixedField_eq_card, hcard]
  have hmul := Module.finrank_mul_finrank F (IntermediateField.fixedField H) L
  rw [hdeg, hfin_H] at hmul
  have hfin_bot : Module.finrank F (IntermediateField.fixedField H) = 1 :=
    mul_right_cancel₀ hp.ne_zero (hmul.trans (one_mul p).symm)
  have hbot : IntermediateField.fixedField H = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp hfin_bot
  have hgalH : IsGalois (IntermediateField.fixedField H) L := IsGalois.of_fixed_field L H
  refine { to_isSeparable := inferInstance, to_normal := ⟨fun x ↦ ?_⟩ }
  have hsplit := @Normal.splits (IntermediateField.fixedField H) L _ _ _ hgalH.to_normal x
  let e : F ≃+* ↥(IntermediateField.fixedField H) :=
    ((IntermediateField.botEquiv F L).symm.trans (IntermediateField.equivOfEq hbot.symm)).toRingEquiv
  have he_alg : ∀ a : F, e a = algebraMap F (IntermediateField.fixedField H) a := fun a ↦ by
    change ((IntermediateField.equivOfEq hbot.symm) ((IntermediateField.botEquiv F L).symm a)) = _
    ext; simp
  have hmap_eq : (minpoly F x).map (algebraMap F (IntermediateField.fixedField H)) =
      (minpoly F x).map e.toRingHom :=
    congrArg (fun φ : F →+* ↥(IntermediateField.fixedField H) ↦ (minpoly F x).map φ)
      (RingHom.ext fun a ↦ (he_alg a).symm)
  have hmin_eq : minpoly (IntermediateField.fixedField H) x =
      (minpoly F x).map (algebraMap F (IntermediateField.fixedField H)) := by
    refine (minpoly.unique' (IntermediateField.fixedField H) x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _)
      (by simp [Polynomial.aeval_map_algebraMap]) ?_).symm
    intro q hq_deg
    by_cases hq_ne : q = 0
    · exact Or.inl hq_ne
    · refine Or.inr fun hq_eval ↦ ?_
      have hq'_ne : q.map e.symm.toRingHom ≠ 0 :=
        (Polynomial.map_ne_zero_iff e.symm.injective).mpr hq_ne
      have hcomp : (algebraMap F L).comp e.symm.toRingHom =
          algebraMap (IntermediateField.fixedField H) L :=
        RingHom.ext fun a ↦ by
          obtain ⟨b, rfl⟩ := e.surjective a
          rw [RingHom.comp_apply, show e.symm.toRingHom (e b) = b from e.symm_apply_apply b,
            he_alg]; rfl
      have hq'_eval : Polynomial.aeval x (q.map e.symm.toRingHom) = 0 := by
        change Polynomial.eval₂ (algebraMap F L) x (q.map e.symm.toRingHom) = 0
        rw [Polynomial.eval₂_map, hcomp]; exact hq_eval
      have hdeg_le := Polynomial.degree_le_of_dvd (minpoly.dvd F x hq'_eval) hq'_ne
      have hd1 : ((minpoly F x).map (algebraMap F (IntermediateField.fixedField H))).degree =
          (minpoly F x).degree :=
        Polynomial.degree_map_eq_of_injective (RingHom.injective _) _
      have hd2 : (q.map e.symm.toRingHom).degree = q.degree :=
        Polynomial.degree_map_eq_of_injective e.symm.injective _
      exact not_lt.mpr hdeg_le (hd1 ▸ hd2 ▸ hq_deg)
  rw [hmin_eq, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hsplit; exact hsplit

private lemma map_ringHom_one {w : New.FinPlace L} (g : GL (Fin 2) (New.LocField w)) :
    Matrix.GeneralLinearGroup.map (1 : New.LocField w →+* New.LocField w) g = g := by
  ext i j; rfl

private lemma locTwistedNorm_conj {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ)
    (h δ : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm σ_loc n (h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h) =
      h⁻¹ * locTwistedNorm σ_loc n δ * Matrix.GeneralLinearGroup.map (σ_loc ^ n) h := by
  induction n with
  | zero => simp [locTwistedNorm, map_ringHom_one]
  | succ n ih =>
    simp only [locTwistedNorm, ih, map_mul, map_inv]
    have hpow : Matrix.GeneralLinearGroup.map σ_loc
        (Matrix.GeneralLinearGroup.map (σ_loc ^ n) h) =
        Matrix.GeneralLinearGroup.map (σ_loc ^ (n + 1)) h := by
      ext i j; simp [pow_succ']
    rw [hpow]
    group

private lemma locTwistedNorm_succ_right {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ) (δ : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm σ_loc (n + 1) δ =
      locTwistedNorm σ_loc n δ * Matrix.GeneralLinearGroup.map (σ_loc ^ n) δ := by
  induction n with
  | zero => simp [locTwistedNorm, map_ringHom_one]
  | succ n ih =>
    conv_lhs => rw [locTwistedNorm]
    rw [ih, map_mul]
    have hpow : Matrix.GeneralLinearGroup.map σ_loc
        (Matrix.GeneralLinearGroup.map (σ_loc ^ n) δ) =
        Matrix.GeneralLinearGroup.map (σ_loc ^ (n + 1)) δ := by
      ext i j; simp [pow_succ']
    rw [hpow, ← mul_assoc, ← locTwistedNorm, ih]

private lemma locTwistedNorm_diag {w : New.FinPlace L}
    (σ_loc : New.LocField w →+* New.LocField w) (n : ℕ) (α₁ α₂ : (New.LocField w)ˣ) :
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 0 =
      ∏ i ∈ Finset.range n, (σ_loc ^ i) α₁.val ∧
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 1 =
      ∏ i ∈ Finset.range n, (σ_loc ^ i) α₂.val ∧
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 1 = 0 ∧
    (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 0 = 0 := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    rcases ih with ⟨h00, h11, h01, h10⟩
    rw [locTwistedNorm, Units.val_mul]
    set M := (Matrix.GeneralLinearGroup.map σ_loc
      (locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂]))).val
    have hM00 : M 0 0 = ∏ i ∈ Finset.range n, (σ_loc ^ (i + 1)) α₁.val := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 0) = _
      rw [h00, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        change (σ_loc * σ_loc ^ i) α₁.val = _; rw [← pow_succ']
    have hM11 : M 1 1 = ∏ i ∈ Finset.range n, (σ_loc ^ (i + 1)) α₂.val := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 1) = _
      rw [h11, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        change (σ_loc * σ_loc ^ i) α₂.val = _; rw [← pow_succ']
    have hM01 : M 0 1 = 0 := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 0 1) = 0
      rw [h01, map_zero]
    have hM10 : M 1 0 = 0 := by
      change σ_loc ((locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂])).val 1 0) = 0
      rw [h10, map_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [hM00, hM10, Finset.prod_range_succ', mul_comm]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [hM11, hM01, Finset.prod_range_succ', mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM11]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM00, hM10]

/-- **Split-torus twisted norm diagonalization**: if `IsLocalNormAt hw σ_loc p δ (diag(μ₁, μ₂))`
with `μ₁ ≠ μ₂`, then `δ` is `σ_loc`-conjugate to a diagonal matrix `diag(α₁, α₂)` with
`localNormAt hw α₁ = μ₁` and `localNormAt hw α₂ = μ₂`. -/
theorem exists_diag_twisted_conj_of_split_norm {v : New.FinPlace F} {w_v : New.FinPlace L}
    (hw : w_v.below F = v) (hw_q : w_v.q = v.q)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v)
    {μ₁ μ₂ : (New.LocField v)ˣ} (hμ_ne : μ₁ ≠ μ₂)
    {δ : GL (Fin 2) (New.LocField w_v)}
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ (TauCeti.diagGL ![μ₁, μ₂])) :
    let σ_loc : New.LocField w_v →+* New.LocField w_v := New.locMap σ.toRingHom hw_fix
    ∃ (h : GL (Fin 2) (New.LocField w_v)) (α₁ α₂ : (New.LocField w_v)ˣ),
      localNormAt hw α₁ = μ₁ ∧ localNormAt hw α₂ = μ₂ ∧
      h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h = TauCeti.diagGL ![α₁, α₂] := by
  have hgal : IsGalois F L := isGalois_of_orderOf_eq_finrank hp hdeg σ hσ_ord
  let σ_loc : New.LocField w_v →+* New.LocField w_v := New.locMap σ.toRingHom hw_fix
  let ι : New.LocField v →+* New.LocField w_v := New.locMap (algebraMap F L) hw
  have h_fix : ∀ i : ℕ, New.FinPlace.comap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) w_v = w_v := by
    intro i
    induction i with
    | zero =>
      ext x
      change RingOfIntegers.mapRingHom (RingHom.id L) x ∈ w_v.asIdeal ↔ x ∈ w_v.asIdeal
      rw [show RingOfIntegers.mapRingHom (RingHom.id L) x = x from RingOfIntegers.ext rfl]
    | succ i ih =>
      ext x
      rw [New.FinPlace.mem_comap]
      have hmul : ((σ ^ (i + 1) : L ≃ₐ[F] L) : L →+* L) =
          ((σ ^ i : L ≃ₐ[F] L) : L →+* L).comp σ.toRingHom := by
        ext y; simp [pow_succ]
      rw [hmul]
      change RingOfIntegers.mapRingHom ((σ ^ i : L ≃ₐ[F] L) : L →+* L)
        (RingOfIntegers.mapRingHom σ.toRingHom x) ∈ w_v.asIdeal ↔ x ∈ w_v.asIdeal
      rw [← New.FinPlace.mem_comap, ih, ← New.FinPlace.mem_comap, hw_fix]
  have hσ_pow_cont : ∀ i : ℕ, Continuous (σ_loc ^ i) := fun i ↦ by
    induction i with
    | zero => simpa using continuous_id
    | succ i ih => rw [pow_succ']; exact (New.continuous_locMap _ hw_fix).comp ih
  have hσ_iter : ∀ (i : ℕ) (z : New.LocField w_v),
      New.locMap ((σ ^ i : L ≃ₐ[F] L) : L →+* L) (h_fix i) z = (σ_loc ^ i) z := fun i z ↦ by
    refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w_v).eq
      (fun x ↦ ?_) (New.continuous_locMap _ (h_fix i)) (hσ_pow_cont i) z
    rw [New.locMap_algebraMap]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ']
      change algebraMap L (New.LocField w_v) (σ ((σ ^ i) x)) =
        σ_loc ((σ_loc ^ i) (algebraMap L (New.LocField w_v) x))
      rw [← ih, New.locMap_algebraMap]
      rfl
  have hσ_pow_p : σ_loc ^ p = 1 := RingHom.ext fun z ↦ by
    rw [← hσ_iter p z]
    have hp1 : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
    refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w_v).eq
      (fun x ↦ ?_) (New.continuous_locMap _ (h_fix p)) continuous_id z
    rw [New.locMap_algebraMap, hp1]; rfl
  have hσ_comp_ι : σ_loc.comp ι = ι := RingHom.ext fun z ↦
    (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F v).eq
      (fun x ↦ by simp [σ.commutes])
      ((New.continuous_locMap _ hw_fix).comp (New.continuous_locMap _ hw))
      (New.continuous_locMap _ hw) z
  have h_norm_prod : ∀ α : (New.LocField w_v)ˣ,
      ι (localNormAt hw α).val = ∏ i ∈ Finset.range p, (σ_loc ^ i) α.val := by
    intro α
    have hcard_gal : Fintype.card Gal(L/F) = p := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
    let eFun : Fin p → Gal(L/F) := fun i ↦ σ ^ (i : ℕ)
    have he_inj : Function.Injective eFun := fun i j hij ↦
      Fin.ext (pow_injOn_Iio_orderOf (hσ_ord ▸ i.isLt) (hσ_ord ▸ j.isLt) hij)
    let e : Fin p ≃ Gal(L/F) :=
      Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr
        ⟨he_inj, by rw [Fintype.card_fin, hcard_gal]⟩)
    have h_unfold : (localNormAt hw α : New.LocField v) =
        New.adeleNorm F L (New.locIdele w_v α).val v := by cases hw; rfl
    rw [h_unfold, ← New.adeleMap_apply (algebraMap F L) hw]
    change (New.finAdeleIncl F L (New.adeleNorm F L (New.locIdele w_v α).val)) w_v = _
    rw [New.finAdeleIncl_adeleNorm]
    have heval : (∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) (New.locIdele w_v α).val) w_v =
        ∏ τ : Gal(L/F), New.adeleMap (τ : L →+* L) (New.locIdele w_v α).val w_v :=
      map_prod (New.evalAt w_v)
        (fun τ : Gal(L/F) ↦ New.adeleMap (τ : L →+* L) (New.locIdele w_v α).val) Finset.univ
    rw [heval, ← Fintype.prod_equiv e _ (fun τ ↦ New.adeleMap (τ : L →+* L)
      (New.locIdele w_v α).val w_v) (fun _ ↦ rfl)]
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (σ_loc ^ i) α.val)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change New.adeleMap ((σ ^ (i : ℕ) : L ≃ₐ[F] L) : L →+* L)
      (New.locIdele w_v α).val w_v = (σ_loc ^ (i : ℕ)) α.val
    rw [New.adeleMap_apply _ (h_fix i), hσ_iter]
    simp [New.locIdele_apply_self]
  obtain ⟨h, hh⟩ := hnorm
  set δ' : GL (Fin 2) (New.LocField w_v) := h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h
  have hNδ' : locTwistedNorm σ_loc p δ' =
      Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) := by
    rw [locTwistedNorm_conj, hσ_pow_p, map_ringHom_one]; exact hh
  have hcomm : δ' * locTwistedNorm σ_loc p δ' = locTwistedNorm σ_loc p δ' * δ' := by
    have hmap_N : Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc p δ') =
        locTwistedNorm σ_loc p δ' := by
      rw [hNδ']
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      change σ_loc (ι ((TauCeti.diagGL ![μ₁, μ₂]).val i j)) =
        ι ((TauCeti.diagGL ![μ₁, μ₂]).val i j)
      rw [← RingHom.comp_apply, hσ_comp_ι]
    calc δ' * locTwistedNorm σ_loc p δ'
        = δ' * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc p δ') := by rw [hmap_N]
      _ = locTwistedNorm σ_loc (p + 1) δ' := rfl
      _ = locTwistedNorm σ_loc p δ' * Matrix.GeneralLinearGroup.map (σ_loc ^ p) δ' :=
          locTwistedNorm_succ_right σ_loc p δ'
      _ = locTwistedNorm σ_loc p δ' * δ' := by rw [hσ_pow_p, map_ringHom_one]
  rw [hNδ'] at hcomm
  have hμ_inj : ι μ₁.val ≠ ι μ₂.val := fun heq ↦ hμ_ne (Units.ext (ι.injective heq))
  have hD :
      (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂])).val 0 0 = ι μ₁.val ∧
      (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂])).val 0 1 = 0 ∧
      (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂])).val 1 0 = 0 ∧
      (Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂])).val 1 1 = ι μ₂.val :=
    ⟨by simp, by simp, by simp, by simp⟩
  have h01 : δ'.val 0 1 = 0 := by
    have hmat := congrArg (fun M : GL (Fin 2) (New.LocField w_v) ↦ M.val 0 1) hcomm
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hD.1, hD.2.1, hD.2.2.2] at hmat
    have hmul0 : δ'.val 0 1 * (ι μ₂.val - ι μ₁.val) = 0 := by linear_combination hmat
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hμ_inj.symm)
  have h10 : δ'.val 1 0 = 0 := by
    have hmat := congrArg (fun M : GL (Fin 2) (New.LocField w_v) ↦ M.val 1 0) hcomm
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hD.1, hD.2.2.1, hD.2.2.2] at hmat
    have hmul0 : δ'.val 1 0 * (ι μ₁.val - ι μ₂.val) = 0 := by linear_combination hmat
    exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hμ_inj)
  have hdet_ne : δ'.val.det ≠ 0 := δ'.det.ne_zero
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet_ne
  let α₁ : (New.LocField w_v)ˣ := Units.mk0 (δ'.val 0 0) (left_ne_zero_of_mul hdet_ne)
  let α₂ : (New.LocField w_v)ˣ := Units.mk0 (δ'.val 1 1) (right_ne_zero_of_mul hdet_ne)
  have hδ'_diag : δ' = TauCeti.diagGL ![α₁, α₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₂, h01, h10]
  have hNdiag := locTwistedNorm_diag σ_loc p α₁ α₂
  rw [← hδ'_diag, hNδ'] at hNdiag
  have hα₁ : localNormAt hw α₁ = μ₁ :=
    Units.ext (ι.injective (by rw [h_norm_prod α₁, ← hNdiag.1]; simp))
  have hα₂ : localNormAt hw α₂ = μ₂ :=
    Units.ext (ι.injective (by rw [h_norm_prod α₂, ← hNdiag.2.1]; simp))
  exact ⟨h, α₁, α₂, hα₁, hα₂, hδ'_diag⟩

end WildGalois

end Lib.HilbertGalois.BaseChange
