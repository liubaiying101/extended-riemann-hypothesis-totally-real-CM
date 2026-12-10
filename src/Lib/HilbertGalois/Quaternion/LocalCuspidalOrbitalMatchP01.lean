module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Existence of a quadratic residue field `K₂ / ResField v₀` and a regular character
`θ : K₂ˣ →* ℂˣ` extending any given character `ω_res : (ResField v₀)ˣ →* ℂˣ`. -/
theorem exists_regularDepth0Char_extending (v₀ : New.FinPlace F)
    (ω_res : (New.ResField v₀)ˣ →* ℂˣ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra (New.ResField v₀) K₂) (θ : K₂ˣ →* ℂˣ),
      IsRegularDepth0Char v₀ K₂ θ ∧
      ∀ x : (New.ResField v₀)ˣ,
        θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom x) = ω_res x := by
  let _ := ‹NumberField.IsTotallyReal F›
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  have h_char : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let K₂ := FiniteField.Extension k (ringChar k) 2
  have : Finite K₂ := inferInstance
  have : Fintype K₂ := Fintype.ofFinite K₂
  let q : ℕ := v₀.q
  have hq_gt : 1 < q := v₀.one_lt_q
  have hcard_k : Fintype.card k = q := by
    rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v₀
  have hcard_K2 : Fintype.card K₂ = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, New.card_ResField v₀]
  have hcard_k_units : Fintype.card kˣ = q - 1 := by
    rw [Fintype.card_units, hcard_k]
  have hcard_K2_units : Fintype.card K₂ˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, hcard_K2]
  have hq2_eq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h1 : 1 ≤ q ^ 2 := by nlinarith
    zify [hq_gt.le, h1]; ring
  let ι : kˣ →* K₂ˣ := Units.map (algebraMap k K₂).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (algebraMap k K₂).injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K₂ˣ)
  have hord_g : orderOf g = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      hcard_K2_units, hq2_eq]
  let H := Subgroup.zpowers (g ^ (q + 1))
  have hcard_H : Nat.card H = q - 1 := by
    rw [Nat.card_zpowers, orderOf_pow, hord_g, mul_comm (q - 1) (q + 1),
      Nat.gcd_eq_right (dvd_mul_right (q + 1) (q - 1)), Nat.mul_div_cancel_left _ (by omega)]
  have hle : ι.range ≤ H := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (ι y))
    have hy_pow : (ι y) ^ (q - 1) = 1 := by
      rw [← map_pow, ← hcard_k_units, pow_card_eq_one, map_one]
    rw [← hm, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord_g] at hy_pow
    have hdvd : ((q + 1 : ℕ) : ℤ) ∣ m := by
      have h1 : ((q + 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) ∣ m * ((q - 1 : ℕ) : ℤ) := by
        simpa [mul_comm] using hy_pow
      exact Int.dvd_of_mul_dvd_mul_right (by omega : ((q - 1 : ℕ) : ℤ) ≠ 0) h1
    obtain ⟨r, rfl⟩ := hdvd
    refine ⟨r, ?_⟩
    change (g ^ (q + 1)) ^ r = ι y
    rw [← _root_.zpow_natCast, ← _root_.zpow_mul, hm]
  have hcard_range : Nat.card ι.range = q - 1 := by
    change Nat.card (Set.range ι) = q - 1
    rw [Nat.card_congr (Equiv.ofInjective ι hι_inj).symm, Nat.card_eq_fintype_card, hcard_k_units]
  have hι_eq_H : ι.range = H := Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_range, hcard_H])
  have hgp : g ^ (q + 1) ∈ ι.range := by rw [hι_eq_H]; exact Subgroup.mem_zpowers (g ^ (q + 1))
  obtain ⟨y₀, hy₀⟩ := hgp
  let c : ℂˣ := ω_res y₀
  let P : Polynomial ℂ := Polynomial.X ^ (q + 1) - Polynomial.C (c : ℂ)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C (c : ℂ) (by omega)
  have hP_deg : P.natDegree = q + 1 := Polynomial.natDegree_X_pow_sub_C (c : ℂ)
  have hP_sep : P.Separable := by
    refine ⟨Polynomial.C (-(c : ℂ)⁻¹),
      Polynomial.C (((q + 1 : ℕ) : ℂ) * (c : ℂ))⁻¹ * Polynomial.X, ?_⟩
    have hq1 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc0 : (c : ℂ) ≠ 0 := c.ne_zero
    have hder : P.derivative = Polynomial.C ((q + 1 : ℕ) : ℂ) * Polynomial.X ^ q := by
      simp [P]
    rw [hder]
    dsimp [P]
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hc0, Polynomial.C_neg,
      Polynomial.C_neg, Polynomial.C_1]
    rw [mul_assoc, mul_left_comm Polynomial.X, ← mul_assoc (Polynomial.C _),
      ← Polynomial.C_mul, show ((q + 1 : ℕ) * (c : ℂ))⁻¹ * (q + 1 : ℕ) = (c : ℂ)⁻¹ by
        field_simp [hq1, hc0], ← pow_succ']
    ring
  have hP_roots_card : P.roots.toFinset.card = q + 1 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P), hP_deg]
  let S_bad : Finset ℂ := P.roots.toFinset.filter fun z ↦ z ^ (q - 1) = 1
  have hbad_lt : S_bad.card < P.roots.toFinset.card := by
    rw [hP_roots_card]
    by_cases hq2 : q = 2
    · have hsub : S_bad ⊆ {1} := fun z hz ↦ by
        simp only [S_bad, Finset.mem_filter, hq2, Nat.reduceSub, pow_one] at hz
        simp [hz.2]
      exact (Finset.card_le_card hsub).trans_lt (by rw [Finset.card_singleton, hq2]; omega)
    · have hq3 : 3 ≤ q := by omega
      let Q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (c : ℂ)
      have hQ_ne : Q ≠ 0 := (Polynomial.monic_X_pow_sub_C (c : ℂ) two_ne_zero).ne_zero
      have hsub : S_bad ⊆ Q.roots.toFinset := fun z hz ↦ by
        simp only [S_bad, Finset.mem_filter, Multiset.mem_toFinset,
          Polynomial.mem_roots hP_monic.ne_zero, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, P] at hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero]
        have hz2 : z ^ 2 * z ^ (q - 1) = (c : ℂ) := by
          rw [← pow_add, show 2 + (q - 1) = q + 1 by omega]; exact hz.1
        rwa [hz.2, mul_one] at hz2
      have hQ_le : Q.roots.toFinset.card ≤ 2 :=
        (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' Q).trans (Polynomial.natDegree_X_pow_sub_C (c : ℂ)).le)
      exact (Finset.card_le_card hsub).trans_lt (hQ_le.trans_lt (by omega))
  obtain ⟨z, hzP, hz_bad⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ hbad_lt.ne (congrArg Finset.card h)⟩)
  have hz_pow : z ^ (q + 1) = (c : ℂ) :=
    sub_eq_zero.mp (by simpa [P, hP_monic.ne_zero] using Multiset.mem_toFinset.mp hzP)
  have hz_ne1 : z ^ (q - 1) ≠ 1 := fun h1 ↦ hz_bad (Finset.mem_filter.mpr ⟨hzP, h1⟩)
  have hz0 : z ≠ 0 := fun h0 ↦ c.ne_zero (by rw [← hz_pow, h0, zero_pow (by omega)])
  let ζ : ℂˣ := Units.mk0 z hz0
  have hζ_pow : ζ ^ (q + 1) = c := Units.ext (by simpa [ζ] using hz_pow)
  have hζ_ord : ζ ^ orderOf g = 1 := by
    have hy₀_pow : y₀ ^ (q - 1) = 1 := hι_inj (by
      rw [map_pow, map_one, hy₀, ← pow_mul, mul_comm, ← hq2_eq, ← hcard_K2_units, pow_card_eq_one])
    rw [hord_g, mul_comm, pow_mul, hζ_pow]
    change (ω_res y₀) ^ (q - 1) = 1
    rw [← map_pow, hy₀_pow, map_one]
  let φ : Multiplicative ℤ →* K₂ˣ :=
    { toFun n := g ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' a b := by simp [_root_.zpow_add] }
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    exact ⟨Multiplicative.ofAdd m, by simpa [φ] using hm⟩
  let ψ : Multiplicative ℤ →* ℂˣ :=
    { toFun n := ζ ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' a b := by simp [_root_.zpow_add] }
  have hker : φ.ker ≤ ψ.ker := fun n hn ↦ by
    rw [MonoidHom.mem_ker] at hn ⊢
    change g ^ (Multiplicative.toAdd n) = 1 at hn
    obtain ⟨m, hm⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hn
    change ζ ^ (Multiplicative.toAdd n) = 1
    rw [hm, _root_.zpow_mul, _root_.zpow_natCast, hζ_ord, _root_.one_zpow]
  let θ : K₂ˣ →* ℂˣ :=
    (QuotientGroup.lift φ.ker ψ hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.toMonoidHom
  have hθg : θ g = ζ := by
    have hg1 : φ (Multiplicative.ofAdd 1) = g := by simp [φ]
    have hinv := (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).apply_symm_apply g
    have hq_eq : (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm g =
        QuotientGroup.mk (Multiplicative.ofAdd 1) := by
      apply (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).injective
      rw [hinv]; exact hg1.symm
    change QuotientGroup.lift φ.ker ψ hker
      ((QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm g) = ζ
    rw [hq_eq, QuotientGroup.lift_mk]; simp [ψ]
  refine ⟨K₂, inferInstance, inferInstance, θ, ⟨FiniteField.finrank_extension k (ringChar k) 2, g, ?_⟩, ?_⟩
  · intro heq
    rw [map_pow, hθg] at heq
    apply hz_ne1
    have h1 : ζ ^ (q - 1) = 1 := by
      rw [← _root_.zpow_natCast, show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega, sub_eq_add_neg,
        _root_.zpow_add, _root_.zpow_natCast, _root_.zpow_neg_one, ← heq, mul_inv_cancel]
    exact congrArg Units.val h1
  · intro x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (show ι x ∈ H from hι_eq_H ▸ ⟨x, rfl⟩)
    have hxm : x = y₀ ^ m := hι_inj (by
      rw [map_zpow, hy₀]; exact hm.symm)
    rw [hm.symm, ← _root_.zpow_natCast, ← _root_.zpow_mul, map_zpow, hθg,
      _root_.zpow_mul, _root_.zpow_natCast, hζ_pow, hxm, map_zpow]

omit [NumberField.IsTotallyReal F] in

lemma finite_hom_conj_eq_inv {H : Type*} [Group H] [Finite H]
    (φ : H →* ℂˣ) (x : H) :
    starRingEnd ℂ (φ x : ℂ) = ((φ x)⁻¹ : ℂ) := by
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hpow : (φ x : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  have hnorm : ‖(φ x : ℂ)‖ = 1 := by
    have hnorm_pow : ‖(φ x : ℂ)‖ ^ n = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn_pos.ne').mp hnorm_pow
  have hmul : (φ x : ℂ) * starRingEnd ℂ (φ x : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  exact eq_inv_of_mul_eq_one_right hmul

lemma mat2_nilpotent_trace_det {k : Type*} [Field k] (N : Matrix (Fin 2) (Fin 2) k)
    (hN : N ^ 2 = 0) : N.trace = 0 ∧ N.det = 0 := by
  have h00 : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0 := by
    have := congr_fun (congr_fun hN 0) 0
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : N 0 1 * (N 0 0 + N 1 1) = 0 := by
    have := congr_fun (congr_fun hN 0) 1
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, show N 0 0 * N 0 1 + N 0 1 * N 1 1 =
      N 0 1 * (N 0 0 + N 1 1) by ring] using this
  have h10 : N 1 0 * (N 0 0 + N 1 1) = 0 := by
    have := congr_fun (congr_fun hN 1) 0
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, show N 1 0 * N 0 0 + N 1 1 * N 1 0 =
      N 1 0 * (N 0 0 + N 1 1) by ring] using this
  have h11 : N 0 1 * N 1 0 + N 1 1 * N 1 1 = 0 := by
    have := congr_fun (congr_fun hN 1) 1
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, mul_comm (N 1 0) (N 0 1)] using this
  have htr : N.trace = 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two]
    by_cases hb : N 0 1 = 0
    · by_cases hc : N 1 0 = 0
      · rw [hb, hc, zero_mul, add_zero] at h00
        rw [hb, hc, zero_mul, zero_add] at h11
        rw [mul_self_eq_zero.mp h00, mul_self_eq_zero.mp h11, add_zero]
      · exact (mul_eq_zero.mp h10).resolve_left hc
    · exact (mul_eq_zero.mp h01).resolve_left hb
  have hdet : N.det = 0 := by
    rw [Matrix.det_fin_two]
    have htr' : N 1 1 = -N 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr)
    rw [htr']
    linear_combination -h00
  exact ⟨htr, hdet⟩

lemma mat2_parabolic_unique_c {k : Type*} [Field k] (M : Matrix (Fin 2) (Fin 2) k)
    {c₁ c₂ : k} (h₁ : (M - Matrix.scalar (Fin 2) c₁) ^ 2 = 0)
    (h₂ : (M - Matrix.scalar (Fin 2) c₂) ^ 2 = 0) : c₁ = c₂ := by
  by_contra hne
  set N := M - Matrix.scalar (Fin 2) c₁
  set δ := c₁ - c₂
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hMN : M - Matrix.scalar (Fin 2) c₂ = N + Matrix.scalar (Fin 2) δ := by
    ext i j
    simp only [N, δ, Matrix.sub_apply, Matrix.add_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hMN] at h₂
  have hcomm : N * Matrix.scalar (Fin 2) δ = Matrix.scalar (Fin 2) δ * N := by
    ext i j
    simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have hsc_pow : (Matrix.scalar (Fin 2) δ) ^ 2 = Matrix.scalar (Fin 2) (δ ^ 2) := by
    rw [sq, ← map_mul, ← sq]
  have hsq : (N + Matrix.scalar (Fin 2) δ) ^ 2 =
      N ^ 2 + 2 * (N * Matrix.scalar (Fin 2) δ) + Matrix.scalar (Fin 2) (δ ^ 2) := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, hcomm, two_mul, ← sq, hsc_pow, sq]
    abel
  rw [hsq, h₁, zero_add] at h₂
  have hmul : N * (2 * (N * Matrix.scalar (Fin 2) δ) + Matrix.scalar (Fin 2) (δ ^ 2)) = 0 := by
    rw [h₂, mul_zero]
  have hN_sc : ∀ (A : Matrix (Fin 2) (Fin 2) k) (t : k), A * Matrix.scalar (Fin 2) t = t • A := by
    intro A t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]
  have hN0 : δ ^ 2 • N = 0 := by
    have hmul' : 2 * (N ^ 2 * Matrix.scalar (Fin 2) δ) +
        N * Matrix.scalar (Fin 2) (δ ^ 2) = 0 := by
      calc 2 * (N ^ 2 * Matrix.scalar (Fin 2) δ) + N * Matrix.scalar (Fin 2) (δ ^ 2)
          = N * (2 * (N * Matrix.scalar (Fin 2) δ) + Matrix.scalar (Fin 2) (δ ^ 2)) := by
            rw [mul_add, ← mul_assoc, sq]; noncomm_ring
        _ = 0 := hmul
    rw [h₁, zero_mul, mul_zero, zero_add, hN_sc] at hmul'
    exact hmul'
  have hN_eq0 : N = 0 := (smul_eq_zero.mp hN0).resolve_left (pow_ne_zero 2 hδ)
  rw [hN_eq0, zero_mul, mul_zero, zero_add] at h₂
  have hδ2 : δ ^ 2 = 0 := by
    have := congr_fun (congr_fun h₂ 0) 0
    simpa [Matrix.scalar_apply] using this
  exact hδ (mul_self_eq_zero.mp (by simpa [sq] using hδ2))

end Lib.HilbertGalois.LCO
