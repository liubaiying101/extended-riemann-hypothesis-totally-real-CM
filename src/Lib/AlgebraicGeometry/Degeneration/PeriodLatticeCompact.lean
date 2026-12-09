module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local Compactness of Complete DVRs and Torus Polyannulus Extension

Develops:
1. Local compactness (`ProperSpace (DVRFrac V E)`) of a complete discrete valuation ring `V` with
   finite residue field (`finite_quotient_pow_maximalIdeal`, `isCompact_closedBall_dvrFrac`,
   `exists_norm_eq_half_zpow_dvrFrac`).
2. Unique extension of a local homomorphism from a torus polyannulus `torusPolyannulus K g δ` to
   the full torus `T(K) = (Fin g → Kˣ)` (`existsUnique_extend_from_polyannulus`).
3. Finite index of an open subgroup of a compact topological group
   (`finite_quotient_of_isOpen_subgroup_of_compactSpace`).
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open IsLocalRing Metric WithZeroMulInt

section LocalCompactness

variable {V E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

/-- Every quotient `V ⧸ maximalIdeal V ^ n` of a DVR with finite residue field is finite. -/
theorem finite_quotient_pow_maximalIdeal [Finite (ResidueField V)] (n : ℕ) :
    Finite (V ⧸ maximalIdeal V ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (V ⧸ (⊤ : Ideal V)) := ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr trivial⟩
    exact Finite.of_subsingleton
  | succ n ih =>
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    let s : (V ⧸ maximalIdeal V ^ n) → V := Function.surjInv Ideal.Quotient.mk_surjective
    let f : (V ⧸ maximalIdeal V ^ n) × ResidueField V → V ⧸ maximalIdeal V ^ (n + 1) :=
      fun p ↦ Ideal.Quotient.mk (maximalIdeal V ^ (n + 1)) (s p.1 + ϖ ^ n * Quotient.out p.2)
    refine Finite.of_surjective f fun z ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx : x - s (Ideal.Quotient.mk (maximalIdeal V ^ n) x) ∈ maximalIdeal V ^ n :=
      Ideal.Quotient.eq.mp (Function.surjInv_eq Ideal.Quotient.mk_surjective _).symm
    have hx' : x - s (Ideal.Quotient.mk (maximalIdeal V ^ n) x) ∈ Ideal.span {ϖ ^ n} := by
      simpa only [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] using hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hx'
    refine ⟨(Ideal.Quotient.mk (maximalIdeal V ^ n) x, Ideal.Quotient.mk (maximalIdeal V) r), ?_⟩
    dsimp only [f]
    rw [Ideal.Quotient.eq]
    have hr' : Quotient.out (Ideal.Quotient.mk (maximalIdeal V) r) - r ∈ maximalIdeal V :=
      Ideal.Quotient.eq.mp (Quotient.out_eq _)
    have hr'' : Quotient.out (Ideal.Quotient.mk (maximalIdeal V) r) - r ∈ Ideal.span {ϖ} := by
      simpa only [← hϖ.maximalIdeal_eq] using hr'
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr''
    have hmem : s (Ideal.Quotient.mk (maximalIdeal V ^ n) x) +
        ϖ ^ n * Quotient.out (Ideal.Quotient.mk (maximalIdeal V) r) - x ∈ Ideal.span {ϖ ^ (n + 1)} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨t, ?_⟩
      calc s (Ideal.Quotient.mk (maximalIdeal V ^ n) x) + ϖ ^ n * Quotient.out _ - x
          = ϖ ^ n * (Quotient.out (Ideal.Quotient.mk (maximalIdeal V) r) - r) := by
            linear_combination -hr
        _ = ϖ ^ (n + 1) * t := by rw [ht, pow_succ]; ring
    simpa only [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq] using hmem

variable [Field E] [Algebra V E] [IsFractionRing V E]

/-- Every unit of `DVRFrac V E` has norm `(1 / 2 : ℝ) ^ k` for some `k : ℤ`. -/
theorem exists_norm_eq_half_zpow_dvrFrac (x : (DVRFrac V E)ˣ) :
    ∃ k : ℤ, ‖(x : DVRFrac V E)‖ = (1 / 2 : ℝ) ^ k := by
  have hx : Valued.v (x : DVRFrac V E) ≠ 0 := (Valuation.zero_iff Valued.v).not.mpr x.ne_zero
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hvϖ : Valued.v (algebraMap V (DVRFrac V E) ϖ) = WithZero.exp (-1 : ℤ) :=
    dvrValuation_uniformizer hϖ
  refine ⟨-(Multiplicative.toAdd m), ?_⟩
  rw [norm_dvrFrac_def, ← hm]
  have hpow : (m : WithZero (Multiplicative ℤ)) =
      (Valued.v (algebraMap V (DVRFrac V E) ϖ)) ^ (-(Multiplicative.toAdd m)) := by
    rw [hvϖ, ← WithZero.exp_zsmul]
    simp [WithZero.exp]
  rw [hpow, map_zpow₀, NNReal.coe_zpow, ← norm_dvrFrac_def, norm_uniformizer_eq hϖ]

/-- Any closed ball around `0` in `DVRFrac V E` is compact when `V` is adically complete with
finite residue field. -/
theorem isCompact_closedBall_dvrFrac [IsAdicComplete (maximalIdeal V) V]
    [Finite (ResidueField V)] (r : ℝ) : IsCompact (closedBall (0 : DVRFrac V E) r) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  set π : DVRFrac V E := algebraMap V (DVRFrac V E) ϖ
  have hπ : ‖π‖ = (1 / 2 : ℝ) := norm_uniformizer_eq hϖ
  have h1 : IsCompact (closedBall (0 : DVRFrac V E) 1) := by
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, isClosed_closedBall.isComplete⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have := finite_quotient_pow_maximalIdeal (V := V) n
    let S : Set (DVRFrac V E) :=
      Set.range fun q : V ⧸ maximalIdeal V ^ n ↦ algebraMap V (DVRFrac V E) (Quotient.out q)
    refine ⟨S, Set.finite_range _, fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    obtain ⟨a, rfl⟩ := (norm_le_one_iff_mem_range x).mp hx
    let q := Ideal.Quotient.mk (maximalIdeal V ^ n) a
    refine Set.mem_iUnion₂.mpr ⟨algebraMap V (DVRFrac V E) (Quotient.out q), ⟨q, rfl⟩, ?_⟩
    rw [mem_ball, dist_eq_norm, ← map_sub]
    have hdvd : ϖ ^ n ∣ a - Quotient.out q := by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
        ← Ideal.Quotient.eq]
      exact (Quotient.out_eq q).symm
    exact ((norm_le_pow_iff hϖ n _).mpr hdvd).trans_lt hn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r * (1 / 2 : ℝ) ^ k ≤ 1 := by
    by_cases hr : r ≤ 0
    · exact ⟨0, by simp; linarith⟩
    · have hrp : 0 < r := lt_of_not_ge hr
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hrp) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, by simpa [← le_div_iff₀' hrp, one_div] using hk.le⟩
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [hπ]; norm_num)
  refine (h1.image (continuous_const.mul continuous_id :
      Continuous fun y : DVRFrac V E ↦ π⁻¹ ^ k * y)).of_isClosed_subset
    isClosed_closedBall fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff] at hx
  refine ⟨π ^ k * x, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, norm_pow, hπ, mul_comm]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans hk
  · simp [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hπ_ne)]

/-- `DVRFrac V E` is a proper metric space when `V` is adically complete with finite residue field. -/
instance properSpace_dvrFrac [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)] :
    ProperSpace (DVRFrac V E) where
  isCompact_closedBall x r := by
    have heq : closedBall x r = (fun y ↦ x + y) '' closedBall 0 r := by
      ext y; simp [mem_closedBall, dist_eq_norm]
    rw [heq]
    exact (isCompact_closedBall_dvrFrac r).image (continuous_const.add continuous_id)

end LocalCompactness

section PolyannulusExtension

/-- The polyannulus `{x | ∀ i, 1 - δ ≤ ‖x i‖ ∧ ‖x i‖ ≤ 1 + δ}` in `(Kˣ)^g`. -/
def torusPolyannulus (K : Type*) [NormedField K] (g : ℕ) (δ : ℝ) : Set (Fin g → Kˣ) :=
  {x | ∀ i, 1 - δ ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ 1 + δ}

/-- The unit torus `{x | ∀ i, ‖x i‖ = 1}` in `(Kˣ)^g`. -/
def unitTorusPoints (K : Type*) [NormedField K] (g : ℕ) : Set (Fin g → Kˣ) :=
  {x | ∀ i, ‖(x i : K)‖ = 1}

/-- The unit torus `unitTorusPoints K g` bundled as a subgroup of `(Kˣ)^g`. -/
def unitTorusSubgroup (K : Type*) [NormedField K] (g : ℕ) : Subgroup (Fin g → Kˣ) where
  carrier := unitTorusPoints K g
  one_mem' _ := by simp
  mul_mem' hx hy i := by simp [hx i, hy i]
  inv_mem' hx i := by simp [hx i]

/-- Every element of `(Kˣ)^g` has an `m`-th root when `K` is algebraically closed and `m > 0`. -/
theorem exists_torus_nth_root {K : Type*} [Field K] [IsAlgClosed K] {g m : ℕ} (hm : 0 < m)
    (x : Fin g → Kˣ) : ∃ y : Fin g → Kˣ, y ^ m = x := by
  have hroot : ∀ i : Fin g, ∃ r : Kˣ, r ^ m = x i := fun i ↦ by
    let p : Polynomial K := Polynomial.X ^ m - Polynomial.C (x i : K)
    have hdeg : p.degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hm]; simp [hm.ne']
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hr; exact (x i).ne_zero hr.symm
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩
  choose y hy using hroot
  exact ⟨y, funext hy⟩

private lemma exists_root_in_polyannulus {K : Type*} [NormedField K] [IsAlgClosed K] {g : ℕ}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : Fin g → Kˣ) :
    ∃ (m : ℕ) (_ : 0 < m) (y : Fin g → Kˣ), y ∈ torusPolyannulus K g δ ∧ y ^ m = x := by
  have hm_i : ∀ i : Fin g, ∃ m : ℕ, 0 < m ∧
      (1 - δ) ^ m ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (1 + δ) ^ m := fun i ↦ by
    have hnorm : 0 < ‖(x i : K)‖ := norm_pos_iff.mpr (x i).ne_zero
    obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hnorm (by linarith : 1 - δ < 1)
    obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hnorm)
      (inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + δ))
    refine ⟨m₁ + m₂ + 1, Nat.succ_pos _, ?_, ?_⟩
    · exact (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)).trans hm₁.le
    · have hm₂' : ((1 + δ)⁻¹) ^ (m₁ + m₂ + 1) ≤ ‖(x i : K)‖⁻¹ :=
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by omega)).trans hm₂.le
      rwa [inv_pow, inv_le_inv₀ (by positivity) hnorm] at hm₂'
  choose m _ hm_lo hm_hi using hm_i
  let M : ℕ := (Finset.univ.sup m) + 1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨y, hy⟩ := exists_torus_nth_root hM x
  refine ⟨M, hM, y, fun i ↦ ?_, hy⟩
  have hMi : m i ≤ M := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  have hpow : ‖(y i : K)‖ ^ M = ‖(x i : K)‖ := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← congr_fun hy i]; rfl
  exact ⟨le_of_pow_le_pow_left₀ hM.ne' (norm_nonneg _)
      (hpow.symm ▸ (pow_le_pow_of_le_one (by linarith) (by linarith) hMi).trans (hm_lo i)),
    le_of_pow_le_pow_left₀ hM.ne' (by linarith)
      (hpow.symm ▸ (hm_hi i).trans (pow_le_pow_right₀ (by linarith) hMi))⟩

private lemma polyannulus_pow_mem {K : Type*} [NormedField K] {g : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {w : Fin g → Kˣ} {m : ℕ}
    (hwm : w ^ m ∈ torusPolyannulus K g δ) : ∀ k ≤ m, w ^ k ∈ torusPolyannulus K g δ := by
  intro k hk i
  have hwk : ‖((w ^ k) i : K)‖ = ‖(w i : K)‖ ^ k := by simp
  have hwm' : ‖((w ^ m) i : K)‖ = ‖(w i : K)‖ ^ m := by simp
  rw [hwk]
  rcases le_total ‖(w i : K)‖ 1 with hle | hge
  · exact ⟨(hwm i).1.trans (by simpa [hwm'] using pow_le_pow_of_le_one (norm_nonneg _) hle hk),
      (pow_le_one₀ (norm_nonneg _) hle).trans (by linarith)⟩
  · exact ⟨by linarith [one_le_pow₀ (a := ‖(w i : K)‖) (n := k) hge],
      (pow_le_pow_right₀ hge hk).trans (by simpa [hwm'] using (hwm i).2)⟩

/-- A local homomorphism on a polyannulus `torusPolyannulus K g δ` extends uniquely to a global
group homomorphism `(Fin g → Kˣ) →* A`. -/
theorem existsUnique_extend_from_polyannulus {K A : Type*} [NormedField K] [IsAlgClosed K]
    [CommGroup A] {g : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (u_loc : torusPolyannulus K g δ → A)
    (h_mul : ∀ x y (hx : x ∈ torusPolyannulus K g δ) (hy : y ∈ torusPolyannulus K g δ)
      (hxy : x * y ∈ torusPolyannulus K g δ),
      u_loc ⟨x * y, hxy⟩ = u_loc ⟨x, hx⟩ * u_loc ⟨y, hy⟩) :
    ∃! u : (Fin g → Kˣ) →* A, ∀ x (hx : x ∈ torusPolyannulus K g δ), u x = u_loc ⟨x, hx⟩ := by
  have hunit_sub : unitTorusPoints K g ⊆ torusPolyannulus K g δ :=
    fun _ hx i ↦ ⟨by linarith [hx i], by linarith [hx i]⟩
  have h1_mem : (1 : Fin g → Kˣ) ∈ torusPolyannulus K g δ := hunit_sub (unitTorusSubgroup K g).one_mem
  have h_one : u_loc ⟨1, h1_mem⟩ = 1 := by
    simpa using (h_mul 1 1 h1_mem h1_mem (by simpa using h1_mem)).symm
  have h_pow : ∀ {w : Fin g → Kˣ} {m : ℕ} (hw : w ∈ torusPolyannulus K g δ)
      (hm : ∀ k ≤ m, w ^ k ∈ torusPolyannulus K g δ),
      u_loc ⟨w ^ m, hm m le_rfl⟩ = (u_loc ⟨w, hw⟩) ^ m := by
    intro w m hw
    induction m with
    | zero => intro _; simpa using h_one
    | succ k ih =>
      intro hk
      have hkm : w ^ k * w ∈ torusPolyannulus K g δ := by
        simpa only [← pow_succ] using hk (k + 1) le_rfl
      have hsub : (⟨w ^ (k + 1), hk (k + 1) le_rfl⟩ : torusPolyannulus K g δ) = ⟨w ^ k * w, hkm⟩ :=
        Subtype.ext (pow_succ w k)
      rw [hsub, h_mul (w ^ k) w (hk k (Nat.le_succ _)) hw hkm,
        ih fun j hj ↦ hk j (hj.trans (Nat.le_succ _)), pow_succ]
  have h_well : ∀ {y₁ y₂ : Fin g → Kˣ} {m₁ m₂ : ℕ}, 0 < m₁ → 0 < m₂ →
      ∀ (hy₁ : y₁ ∈ torusPolyannulus K g δ) (hy₂ : y₂ ∈ torusPolyannulus K g δ),
      y₁ ^ m₁ = y₂ ^ m₂ → (u_loc ⟨y₁, hy₁⟩) ^ m₁ = (u_loc ⟨y₂, hy₂⟩) ^ m₂ := by
    intro y₁ y₂ m₁ m₂ hm₁ hm₂ hy₁ hy₂ heq
    obtain ⟨w, hw_pow⟩ := exists_torus_nth_root (Nat.mul_pos hm₁ hm₂) (y₁ ^ m₁)
    have h_reduce : ∀ {y : Fin g → Kˣ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
        (hy : y ∈ torusPolyannulus K g δ) (hwab : w ^ (a * b) = y ^ a),
        ∃ hw : w ∈ torusPolyannulus K g δ, (u_loc ⟨y, hy⟩) ^ a = (u_loc ⟨w, hw⟩) ^ (a * b) := by
      intro y a b ha hb hy hwab
      have hwb_norm : ∀ i, ‖((w ^ b) i : K)‖ = ‖(y i : K)‖ := fun i ↦ by
        apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) ha.ne').mp
        calc ‖((w ^ b) i : K)‖ ^ a = ‖(((w ^ b) ^ a) i : K)‖ := by simp
          _ = ‖((y ^ a) i : K)‖ := by rw [← pow_mul, mul_comm b a, hwab]
          _ = ‖(y i : K)‖ ^ a := by simp
      have hwb : w ^ b ∈ torusPolyannulus K g δ := fun i ↦ by rw [hwb_norm i]; exact hy i
      have hw_mem : w ∈ torusPolyannulus K g δ := fun i ↦ by
        have hpow_wb : ‖(w i : K)‖ ^ b = ‖(y i : K)‖ := by
          rw [← hwb_norm i]; simp
        have hlo : (1 - δ) ^ b ≤ ‖(w i : K)‖ ^ b := by
          rw [hpow_wb]
          exact (pow_le_pow_of_le_one (by linarith) (by linarith) hb).trans (by simpa using (hy i).1)
        have hhi : ‖(w i : K)‖ ^ b ≤ (1 + δ) ^ b := by
          rw [hpow_wb]
          exact (hy i).2.trans (le_self_pow₀ (by linarith) hb.ne')
        exact ⟨le_of_pow_le_pow_left₀ hb.ne' (norm_nonneg _) hlo,
          le_of_pow_le_pow_left₀ hb.ne' (by positivity) hhi⟩
      have hz : y * (w ^ b)⁻¹ ∈ unitTorusPoints K g := fun i ↦ by
        simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul,
          norm_inv, hwb_norm i]
        exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr ((y i).ne_zero))
      have hmul_y := h_mul (w ^ b) (y * (w ^ b)⁻¹) hwb (hunit_sub hz) (by simpa using hy)
      have hz_pow : (y * (w ^ b)⁻¹) ^ a = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm b a, hwab, mul_inv_cancel]
      have hu_z : (u_loc ⟨y * (w ^ b)⁻¹, hunit_sub hz⟩) ^ a = 1 := by
        rw [← h_pow (hunit_sub hz) fun k _ ↦ hunit_sub ((unitTorusSubgroup K g).pow_mem hz k)]
        simp [hz_pow, h_one]
      refine ⟨hw_mem, ?_⟩
      have h_eq : u_loc ⟨y, hy⟩ = u_loc ⟨w ^ b, hwb⟩ * u_loc ⟨y * (w ^ b)⁻¹, hunit_sub hz⟩ := by
        simpa using hmul_y
      rw [h_eq, mul_pow, hu_z, mul_one, h_pow hw_mem (polyannulus_pow_mem hδ0 hwb), ← pow_mul,
        mul_comm b a]
    obtain ⟨hw1, h1⟩ := h_reduce hm₁ hm₂ hy₁ hw_pow
    obtain ⟨hw2, h2⟩ := h_reduce hm₂ hm₁ hy₂ (by rw [mul_comm, hw_pow, heq])
    rw [h1, h2, mul_comm m₁ m₂]
  let raw : (Fin g → Kˣ) → A := fun x ↦
    let h := exists_root_in_polyannulus hδ0 hδ1 x
    (u_loc ⟨h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.1⟩) ^ h.choose
  have hraw : ∀ {x y : Fin g → Kˣ} {m : ℕ} (hm : 0 < m) (hy : y ∈ torusPolyannulus K g δ),
      y ^ m = x → raw x = (u_loc ⟨y, hy⟩) ^ m := fun {x y m} hm hy hyx ↦ by
    dsimp only [raw]
    set h := exists_root_in_polyannulus hδ0 hδ1 x
    exact h_well h.choose_spec.choose hm h.choose_spec.choose_spec.choose_spec.1 hy
      (h.choose_spec.choose_spec.choose_spec.2.trans hyx.symm)
  let u : (Fin g → Kˣ) →* A :=
    { toFun := raw
      map_one' := by rw [hraw zero_lt_one h1_mem (pow_one _), pow_one, h_one]
      map_mul' := fun x₁ x₂ ↦ by
        obtain ⟨m₁, hm₁, y₁, hy₁, hy₁_pow⟩ :=
          exists_root_in_polyannulus (δ := δ / 3) (by linarith) (by linarith) x₁
        obtain ⟨m₂, hm₂, y₂, hy₂, hy₂_pow⟩ :=
          exists_root_in_polyannulus (δ := δ / 3) (by linarith) (by linarith) x₂
        let m := m₁ * m₂
        have hm : 0 < m := Nat.mul_pos hm₁ hm₂
        obtain ⟨z₁, hz₁_pow⟩ := exists_torus_nth_root hm x₁
        obtain ⟨z₂, hz₂_pow⟩ := exists_torus_nth_root hm x₂
        have hz_sub : ∀ {x y z : Fin g → Kˣ} {a b : ℕ}, 0 < a → 0 < b →
            y ∈ torusPolyannulus K g (δ / 3) → y ^ a = x → z ^ (a * b) = x →
            z ∈ torusPolyannulus K g (δ / 3) := by
          intro x y z a b ha hb hy hyx hzx i
          have hn : ‖(z i : K)‖ ^ (a * b) = ‖(y i : K)‖ ^ a := by
            calc ‖(z i : K)‖ ^ (a * b) = ‖((z ^ (a * b)) i : K)‖ := by simp
              _ = ‖((y ^ a) i : K)‖ := by rw [hzx, ← hyx]
              _ = ‖(y i : K)‖ ^ a := by simp
          have h1 : (1 - δ / 3) ^ (a * b) ≤ ‖(z i : K)‖ ^ (a * b) := by
            rw [hn]
            exact (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_mul_of_pos_right a hb)).trans
              (pow_le_pow_left₀ (by linarith) (hy i).1 a)
          have h2 : ‖(z i : K)‖ ^ (a * b) ≤ (1 + δ / 3) ^ (a * b) := by
            rw [hn]
            exact (pow_le_pow_left₀ (norm_nonneg _) (hy i).2 a).trans
              (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right a hb))
          exact ⟨le_of_pow_le_pow_left₀ (Nat.mul_pos ha hb).ne' (norm_nonneg _) h1,
            le_of_pow_le_pow_left₀ (Nat.mul_pos ha hb).ne' (by linarith) h2⟩
        have hz₁' : z₁ ∈ torusPolyannulus K g (δ / 3) := hz_sub hm₁ hm₂ hy₁ hy₁_pow hz₁_pow
        have hz₂' : z₂ ∈ torusPolyannulus K g (δ / 3) :=
          hz_sub hm₂ hm₁ hy₂ hy₂_pow (by rwa [mul_comm m₂ m₁])
        have hsub : torusPolyannulus K g (δ / 3) ⊆ torusPolyannulus K g δ :=
          fun _ hw i ↦ ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩
        have hz₁₂ : z₁ * z₂ ∈ torusPolyannulus K g δ := fun i ↦ by
          have h1 := (hz₁' i).1; have h2 := (hz₁' i).2
          have h3 := (hz₂' i).1; have h4 := (hz₂' i).2
          simp only [Pi.mul_apply, Units.val_mul, norm_mul]
          refine ⟨?_, ?_⟩
          · nlinarith [mul_self_nonneg δ]
          · nlinarith [show δ * δ ≤ δ by nlinarith]
        rw [hraw hm hz₁₂ (by rw [mul_pow, hz₁_pow, hz₂_pow]),
          hraw hm (hsub hz₁') hz₁_pow, hraw hm (hsub hz₂') hz₂_pow,
          h_mul z₁ z₂ (hsub hz₁') (hsub hz₂') hz₁₂, mul_pow] }
  refine ⟨u, fun x hx ↦ ?_, fun u' hu' ↦ ?_⟩
  · exact (hraw zero_lt_one hx (pow_one x)).trans (pow_one _)
  · refine DFunLike.ext u' u fun x ↦ ?_
    obtain ⟨m, _, y, hy, hyx⟩ := exists_root_in_polyannulus hδ0 hδ1 x
    rw [← hyx, map_pow, map_pow, hu' y hy]
    change (u_loc ⟨y, hy⟩) ^ m = (raw y) ^ m
    rw [hraw zero_lt_one hy (pow_one y), pow_one]

/-- An open subgroup of a compact topological group has finite index. -/
theorem finite_quotient_of_isOpen_subgroup_of_compactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) : Finite (G ⧸ H) := by
  have := QuotientGroup.discreteTopology hH
  exact finite_of_compact_of_discrete

end PolyannulusExtension

end Lib.AlgebraicGeometry.Degeneration
