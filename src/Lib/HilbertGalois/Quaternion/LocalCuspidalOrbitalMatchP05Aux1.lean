module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP03
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_norm_sq_sum_S3 (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (θ : K₂ˣ →* ℂˣ) (hreg : IsRegularDepth0Char v₀ K₂ θ)
    [Fintype (New.ResField v₀)] [Fintype (GL (Fin 2) (New.ResField v₀))] :
    let k := New.ResField v₀
    let G := GL (Fin 2) k
    let S₀ : Finset G := Finset.univ.filter fun M =>
      ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c
    let S₁ : Finset G := Finset.univ.filter fun M =>
      M ∉ S₀ ∧ ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0
    let S₂ : Finset G := Finset.univ.filter fun M =>
      M ∉ S₀ ∧ M ∉ S₁ ∧ ∃ a b : kˣ, a ≠ b ∧
        (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧ (M.det : k) = a.1 * b.1
    let S₃ : Finset G := Finset.univ.filter fun M => M ∉ S₀ ∧ M ∉ S₁ ∧ M ∉ S₂
    ∑ M ∈ S₃, depth0CuspidalChar v₀ K₂ θ M * depth0CuspidalChar v₀ K₂ θ M⁻¹ =
      (v₀.q : ℂ) * ((v₀.q : ℂ) - 1) ^ 3 := by
  intro k G S₀ S₁ S₂ S₃
  have hdim : Module.finrank k K₂ = 2 := hreg.1
  have : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Finite K₂ := Module.finite_of_finite k
  have : Fintype K₂ := Fintype.ofFinite K₂
  let q : ℕ := v₀.q
  have hq_gt : 1 < q := v₀.one_lt_q
  have hcard_k : Fintype.card k = q := by
    rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v₀
  have hcard_k_units : Fintype.card kˣ = q - 1 := by rw [Fintype.card_units, hcard_k]
  have hcard_K2 : Fintype.card K₂ = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k), hdim,
      New.card_ResField v₀]
  have hcard_K2_units : Fintype.card K₂ˣ = q ^ 2 - 1 := by rw [Fintype.card_units, hcard_K2]
  let f : G → ℂ := fun M => depth0CuspidalChar v₀ K₂ θ M * depth0CuspidalChar v₀ K₂ θ M⁻¹
  let K2NonK := {x : K₂ˣ // x.1 ^ q ≠ x.1}
  have htrK_ex : ∀ x : K2NonK, ∃ t : k, algebraMap k K₂ t = x.1.1 + x.1.1 ^ q := by
    intro x
    rw [← k2_mem_range_iff_pow_q v₀ K₂ hdim]
    rw [k2_add_pow_q v₀ K₂ hdim, ← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim, add_comm]
  have hdetK_ex : ∀ x : K2NonK, ∃ d : kˣ, algebraMap k K₂ d.1 = x.1.1 * x.1.1 ^ q := by
    intro x
    have hr : ∃ d0 : k, algebraMap k K₂ d0 = x.1.1 * x.1.1 ^ q := by
      rw [← k2_mem_range_iff_pow_q v₀ K₂ hdim, mul_pow, ← pow_mul, ← sq,
        k2_pow_q_sq v₀ K₂ hdim, mul_comm]
    obtain ⟨d0, hd0⟩ := hr
    have hd0_ne : d0 ≠ 0 := by
      rintro rfl
      rw [map_zero] at hd0
      exact (mul_ne_zero x.1.ne_zero (pow_ne_zero q x.1.ne_zero)) hd0.symm
    exact ⟨Units.mk0 d0 hd0_ne, hd0⟩
  let trK : K2NonK → k := fun x => (htrK_ex x).choose
  let detK : K2NonK → kˣ := fun x => (hdetK_ex x).choose
  have htrK_spec : ∀ x : K2NonK, algebraMap k K₂ (trK x) = x.1.1 + x.1.1 ^ q :=
    fun x => (htrK_ex x).choose_spec
  have hdetK_spec : ∀ x : K2NonK, algebraMap k K₂ (detK x).1 = x.1.1 * x.1.1 ^ q :=
    fun x => (hdetK_ex x).choose_spec
  let M_of : K2NonK × k × kˣ → G := fun ⟨x, a, e⟩ =>
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![a, (a * (trK x - a) - (detK x).1) / e.1; e.1, trK x - a] (by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [div_mul_cancel₀ _ e.ne_zero]
        ring_nf
        exact (detK x).ne_zero)
  have hM_of_cp : ∀ z : K2NonK × k × kˣ,
      (((M_of z : G) : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂) =
        (Polynomial.X - Polynomial.C z.1.1.1) * (Polynomial.X - Polynomial.C (z.1.1.1 ^ q)) := by
    rintro ⟨x, a, e⟩
    have htr_M : ((M_of (x, a, e) : G) : Matrix (Fin 2) (Fin 2) k).trace = trK x := by
      simp [M_of, Matrix.trace, Fin.sum_univ_two]
    have hdet_M : ((M_of (x, a, e)).det : k) = (detK x).1 := by
      rw [GeneralLinearGroup.val_det_apply]
      simp [M_of, Matrix.det_fin_two, div_mul_cancel₀ _ e.ne_zero]
    rw [Matrix.charpoly_fin_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
      ← GeneralLinearGroup.val_det_apply, htr_M, hdet_M, htrK_spec x, hdetK_spec x]
    simp only [map_add, map_mul]
    ring
  have hM_of_mem : ∀ z : K2NonK × k × kˣ, M_of z ∈ S₃ := by
    intro z
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro c hc
      have h10 := congrArg (fun M : G => (M : Matrix (Fin 2) (Fin 2) k) 1 0) hc
      simp [M_of, Matrix.GeneralLinearGroup.scalar] at h10
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
      intro _ c hc
      obtain ⟨htrN, hdetN⟩ := mat2_nilpotent_trace_det _ hc
      have htr0 : ((M_of z : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1).trace =
          (M_of z : Matrix (Fin 2) (Fin 2) k).trace - (c.1 + c.1) := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
      rw [htr0] at htrN
      have htr' : (M_of z : Matrix (Fin 2) (Fin 2) k).trace = c.1 + c.1 := sub_eq_zero.mp htrN
      have hdet0 : ((M_of z : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1).det =
          (M_of z).det.1 - c.1 * (M_of z : Matrix (Fin 2) (Fin 2) k).trace + c.1 * c.1 := by
        simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
      rw [hdet0, htr'] at hdetN
      have hdet' : (M_of z).det.1 = c.1 * c.1 := by linear_combination hdetN
      have hroot : (((M_of z : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂)).IsRoot
          (algebraMap k K₂ c.1) := by
        rw [Polynomial.IsRoot, Matrix.charpoly_fin_two]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          ← GeneralLinearGroup.val_det_apply, htr', hdet', map_add, map_mul]
        ring
      rw [hM_of_cp z, Polynomial.IsRoot] at hroot
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hroot
      have hpowq : ∀ w : K₂, algebraMap k K₂ c.1 = w → w ^ q = w := by
        rintro w rfl; rw [← map_pow, res_pow_q]
      rcases hroot with h1 | h2
      · exact z.1.2 (hpowq _ h1)
      · have hpow := hpowq _ h2
        rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim] at hpow
        exact z.1.2 hpow.symm
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
      intro _ _ a b hab htr hdet
      have hroot : (((M_of z : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂)).IsRoot
          (algebraMap k K₂ a.1) := by
        rw [Polynomial.IsRoot, Matrix.charpoly_fin_two]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          ← GeneralLinearGroup.val_det_apply, htr, hdet, map_add, map_mul]
        ring
      rw [hM_of_cp z, Polynomial.IsRoot] at hroot
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hroot
      have hpowq : ∀ w : K₂, algebraMap k K₂ a.1 = w → w ^ q = w := by
        rintro w rfl; rw [← map_pow, res_pow_q]
      rcases hroot with h1 | h2
      · exact z.1.2 (hpowq _ h1)
      · have hpow := hpowq _ h2
        rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim] at hpow
        exact z.1.2 hpow.symm
  have h_fiber : ∀ M ∈ S₃, (Finset.univ.filter (fun z : K2NonK × k × kˣ => M_of z = M)).card = 2 := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨-, hnot0, hnot1, hnot2⟩ := hM
    have hnot_parab : ¬ ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
      intro hc; apply hnot1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot0, hc⟩
    have hnot_split : ¬ ∃ a b : kˣ, a ≠ b ∧
        (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧ (M.det : k) = a.1 * b.1 := by
      intro hs; apply hnot2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot0, hnot1, hs⟩
    obtain ⟨x, hx_ne, hcp⟩ := mat2_elliptic_exists_roots v₀ K₂ hdim M hnot_parab hnot_split
    have hM10_ne0 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0 := by
      intro h10
      have hno_root : ∀ a : k, ¬ (M : Matrix (Fin 2) (Fin 2) k).charpoly.IsRoot a := by
        intro a ha
        have ha' : ((M : Matrix (Fin 2) (Fin 2) k).charpoly.map (algebraMap k K₂)).IsRoot
            (algebraMap k K₂ a) := by
          simpa [Polynomial.IsRoot, Polynomial.eval_map] using congrArg (algebraMap k K₂) ha
        rw [hcp] at ha'
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at ha'
        have hpowq : ∀ w : K₂, algebraMap k K₂ a = w → w ^ q = w := by
          rintro w rfl; rw [← map_pow, res_pow_q]
        rcases ha' with h1 | h2
        · exact hx_ne (hpowq _ h1)
        · have hpow := hpowq _ h2
          rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim] at hpow
          exact hx_ne hpow.symm
      apply hno_root ((M : Matrix (Fin 2) (Fin 2) k) 0 0)
      rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C, Matrix.trace, Matrix.det_fin_two]
      simp [Fin.sum_univ_two, h10]; ring
    let x1 : K2NonK := ⟨x, hx_ne⟩
    have hx2_ne : (x ^ q).1 ^ q ≠ (x ^ q).1 := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim]
      exact hx_ne.symm
    let x2 : K2NonK := ⟨x ^ q, hx2_ne⟩
    let a0 : k := (M : Matrix (Fin 2) (Fin 2) k) 0 0
    let e0 : kˣ := Units.mk0 ((M : Matrix (Fin 2) (Fin 2) k) 1 0) hM10_ne0
    have hz_eq : ∀ y : K2NonK, (y = x1 ∨ y = x2) → M_of (y, a0, e0) = M := by
      intro y hy
      obtain ⟨htr_M, hdet_M⟩ := mat2_charpoly_roots_tr_det hcp
      have htr_y : trK y = (M : Matrix (Fin 2) (Fin 2) k).trace := by
        apply (algebraMap k K₂).injective
        rw [htrK_spec y, htr_M]
        rcases hy with rfl | rfl
        · rfl
        · change x.1 ^ q + (x.1 ^ q) ^ q = x.1 + x.1 ^ v₀.q
          rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim, add_comm]
      have hdet_y : (detK y).1 = (M.det : k) := by
        apply (algebraMap k K₂).injective
        rw [hdetK_spec y, hdet_M]
        rcases hy with rfl | rfl
        · rfl
        · change x.1 ^ q * (x.1 ^ q) ^ q = x.1 * x.1 ^ v₀.q
          rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim, mul_comm]
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j
      · simp [M_of, a0]
      · have htr' : M.val 0 0 + M.val 1 1 = trK y := by
          simpa [Matrix.trace, Fin.sum_univ_two] using htr_y.symm
        have hdet' : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = (detK y).1 := by
          simpa [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using hdet_y.symm
        have h11 : M.val 1 1 = trK y - M.val 0 0 := eq_sub_of_add_eq' htr'
        have h01 : (M.val 0 0 * (trK y - M.val 0 0) - (detK y).1) / M.val 1 0 = M.val 0 1 := by
          rw [← h11, ← hdet']
          field_simp [hM10_ne0]; ring
        simpa [M_of, a0, e0] using h01
      · simp [M_of, e0]
      · have htr' : M.val 0 0 + M.val 1 1 = trK y := by
          simpa [Matrix.trace, Fin.sum_univ_two] using htr_y.symm
        simpa [M_of, a0] using (eq_sub_of_add_eq' htr').symm
    have hset : Finset.univ.filter (fun z : K2NonK × k × kˣ => M_of z = M) =
        {(x1, a0, e0), (x2, a0, e0)} := by
      ext ⟨y, a, e⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hMeq
        have ha_eq : a = a0 := by
          have := congrArg (fun A : G => (A : Matrix (Fin 2) (Fin 2) k) 0 0) hMeq
          simpa [M_of, a0] using this
        have he_eq : e = e0 := Units.ext (by
          have := congrArg (fun A : G => (A : Matrix (Fin 2) (Fin 2) k) 1 0) hMeq
          simpa [M_of, e0] using this)
        have hcp_eq : (Polynomial.X - Polynomial.C y.1.1) * (Polynomial.X - Polynomial.C (y.1.1 ^ q)) =
            (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ q)) := by
          rw [← hM_of_cp (y, a, e), hMeq, hcp]
        have hev := congrArg (Polynomial.eval y.1.1) hcp_eq
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul, zero_eq_mul, sub_eq_zero] at hev
        rcases hev with h1 | h2
        · left; exact ⟨Subtype.ext (Units.ext h1), ha_eq, he_eq⟩
        · right; exact ⟨Subtype.ext (Units.ext h2), ha_eq, he_eq⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact hz_eq x1 (Or.inl rfl)
        · exact hz_eq x2 (Or.inr rfl)
    have hne_pair : (x1, a0, e0) ≠ (x2, a0, e0) := by
      intro h
      apply hx_ne
      have h1 : x1.1.1 = x2.1.1 := congrArg (fun z : K2NonK × k × kˣ => z.1.1.1) h
      simpa [x1, x2] using h1.symm
    rw [hset, Finset.card_pair hne_pair]
  have h2sum : (2 : ℂ) * ∑ M ∈ S₃, f M = ∑ z : K2NonK × k × kˣ, f (M_of z) := by
    have hnat : ∀ M ∈ S₃, (2 : ℂ) * f M =
        ∑ z ∈ Finset.univ.filter (fun z : K2NonK × k × kˣ => M_of z = M), f (M_of z) := by
      intro M hM
      rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2],
        Finset.sum_const, h_fiber M hM, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum, Finset.sum_congr rfl hnat, ← Finset.sum_fiberwise_of_maps_to
      (fun z _ => hM_of_mem z) (fun z => f (M_of z))]
  have hfz : ∀ z : K2NonK × k × kˣ, f (M_of z) =
      2 + (θ (z.1.1 ^ (q - 1)) : ℂ) + ((θ (z.1.1 ^ (q - 1)))⁻¹ : ℂ) := by
    rintro ⟨x, a, e⟩
    have hval := depth0CuspidalChar_elliptic v₀ K₂ hdim θ x.2 (hM_of_cp (x, a, e))
    have hinv := depth0CuspidalChar_inv v₀ K₂ hdim θ (M_of (x, a, e))
    simp only [f, hinv, hval, map_neg, map_add, finite_hom_conj_eq_inv]
    have hx1 := mul_inv_cancel₀ (Units.ne_zero (θ x.1))
    have hx2 := mul_inv_cancel₀ (Units.ne_zero (θ (x.1 ^ q)))
    have hxq_inv : (θ x.1 : ℂ) * ((θ (x.1 ^ q) : ℂ)⁻¹) + (θ (x.1 ^ q) : ℂ) * ((θ x.1 : ℂ)⁻¹) =
        (θ (x.1 ^ (q - 1)) : ℂ) + ((θ (x.1 ^ (q - 1)))⁻¹ : ℂ) := by
      have hpow_eq : x.1 ^ q = x.1 * x.1 ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq_gt.le]
      rw [hpow_eq, map_mul, Units.val_mul, mul_inv]
      field_simp [Units.ne_zero (θ x.1), Units.ne_zero (θ (x.1 ^ (q - 1)))]
      ring
    calc (-((θ x.1 : ℂ) + (θ (x.1 ^ q) : ℂ))) * (-(((θ x.1)⁻¹ : ℂ) + ((θ (x.1 ^ q))⁻¹ : ℂ)))
        = (θ x.1 : ℂ) * ((θ x.1)⁻¹ : ℂ) + (θ (x.1 ^ q) : ℂ) * ((θ (x.1 ^ q))⁻¹ : ℂ) +
            ((θ x.1 : ℂ) * ((θ (x.1 ^ q))⁻¹ : ℂ) + (θ (x.1 ^ q) : ℂ) * ((θ x.1)⁻¹ : ℂ)) := by
          ring
      _ = 1 + 1 + ((θ (x.1 ^ (q - 1)) : ℂ) + ((θ (x.1 ^ (q - 1)))⁻¹ : ℂ)) := by
          rw [hx1, hx2, hxq_inv]
      _ = 2 + (θ (x.1 ^ (q - 1)) : ℂ) + ((θ (x.1 ^ (q - 1)))⁻¹ : ℂ) := by ring
  have h_char_sum : ∑ x : K₂ˣ, (θ (x ^ (q - 1)) : ℂ) = 0 := by
    let ψ : K₂ˣ →* ℂˣ :=
      { toFun := fun x => θ (x ^ (q - 1))
        map_one' := by simp
        map_mul' := fun x y => by rw [mul_pow, map_mul] }
    obtain ⟨x₀, hx₀⟩ := hreg.2
    have hψx₀ : ψ x₀ ≠ 1 := by
      intro heq
      apply hx₀
      have hpow_eq : x₀ ^ v₀.q = x₀ * x₀ ^ (q - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq_gt.le]
      rw [hpow_eq, map_mul, show θ (x₀ ^ (q - 1)) = 1 from heq, mul_one]
    have hshift : (ψ x₀ : ℂ) * ∑ x : K₂ˣ, (ψ x : ℂ) = ∑ x : K₂ˣ, (ψ x : ℂ) := by
      rw [Finset.mul_sum]
      simp_rw [← Units.val_mul, ← map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft x₀) _ _ fun x => rfl
    have hmul0 : ((ψ x₀ : ℂ) - 1) * ∑ x : K₂ˣ, (ψ x : ℂ) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr fun h => hψx₀ (Units.ext h))
  have h_char_sum_inv : ∑ x : K₂ˣ, ((θ (x ^ (q - 1)))⁻¹ : ℂ) = 0 := by
    have h0 : ∑ x : K₂ˣ, ((θ (x ^ (q - 1)))⁻¹ : ℂ) =
        starRingEnd ℂ (∑ x : K₂ˣ, (θ (x ^ (q - 1)) : ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [finite_hom_conj_eq_inv]
    rw [h0, h_char_sum, map_zero]
  let ι : kˣ →* K₂ˣ := Units.map (algebraMap k K₂).toMonoidHom
  have hι_inj : Function.Injective ι := Units.map_injective (algebraMap k K₂).injective
  have h_compl : ∀ x : K₂ˣ, x.1 ^ q = x.1 ↔ x ∈ Set.range ι := by
    intro x
    rw [k2_mem_range_iff_pow_q v₀ K₂ hdim]
    constructor
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact x.ne_zero hc.symm
      exact ⟨Units.mk0 c hc0, Units.ext hc⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c.1, rfl⟩
  have h_triv_ι : ∀ c : kˣ, θ ((ι c) ^ (q - 1)) = 1 := by
    intro c
    have hpow : c ^ (q - 1) = 1 := by
      rw [← hcard_k_units]; exact pow_card_eq_one
    rw [← map_pow, hpow, map_one, map_one]
  have h_sum_K2NonK : ∑ x : K2NonK, (2 + (θ (x.1 ^ (q - 1)) : ℂ) + ((θ (x.1 ^ (q - 1)))⁻¹ : ℂ)) =
      2 * ((q : ℂ) - 1) ^ 2 := by
    have hsplit_K2 : ∀ g : K₂ˣ → ℂ,
        ∑ x : K2NonK, g x.1 = (∑ x : K₂ˣ, g x) - ∑ c : kˣ, g (ι c) := by
      intro g
      have h1 : ∑ x : K2NonK, g x.1 =
          ∑ x ∈ Finset.univ.filter (fun x : K₂ˣ => x.1 ^ q ≠ x.1), g x :=
        (Finset.sum_subtype (Finset.univ.filter _) (fun x => by simp) g).symm
      have h2 : ∑ c : kˣ, g (ι c) =
          ∑ x ∈ Finset.univ.filter (fun x : K₂ˣ => x.1 ^ q = x.1), g x := by
        have him : Finset.univ.filter (fun x : K₂ˣ => x.1 ^ q = x.1) = Finset.univ.image ι := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, h_compl x,
            Set.mem_range]
        rw [him, Finset.sum_image (fun c₁ _ c₂ _ h => hι_inj h)]
      have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : K₂ˣ => x.1 ^ q = x.1) g
      rw [h1, h2]
      linear_combination h3
    have hS_const : ∑ x : K2NonK, (2 : ℂ) = 2 * ((q : ℂ) ^ 2 - (q : ℂ)) := by
      rw [hsplit_K2 (fun _ => (2 : ℂ))]
      simp only [Finset.sum_const, Finset.card_univ, hcard_K2_units, hcard_k_units, nsmul_eq_mul,
        Nat.cast_sub (by nlinarith : 1 ≤ q ^ 2), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_pow,
        Nat.cast_one]
      ring
    have hS_pos : ∑ x : K2NonK, (θ (x.1 ^ (q - 1)) : ℂ) = -((q : ℂ) - 1) := by
      rw [hsplit_K2 (fun x => (θ (x ^ (q - 1)) : ℂ)), h_char_sum, zero_sub]
      simp only [h_triv_ι, Units.val_one, Finset.sum_const, Finset.card_univ, hcard_k_units,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hS_neg : ∑ x : K2NonK, ((θ (x.1 ^ (q - 1)))⁻¹ : ℂ) = -((q : ℂ) - 1) := by
      rw [hsplit_K2 (fun x => ((θ (x ^ (q - 1)))⁻¹ : ℂ)), h_char_sum_inv, zero_sub]
      simp only [h_triv_ι, inv_one, Units.val_one, Finset.sum_const, Finset.card_univ,
        hcard_k_units, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    simp only [Finset.sum_add_distrib]
    rw [hS_const, hS_pos, hS_neg]
    ring
  have hsum_prod : ∑ z : K2NonK × k × kˣ, f (M_of z) =
      2 * (q : ℂ) * ((q : ℂ) - 1) ^ 3 := by
    simp_rw [hfz, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, hcard_k_units, hcard_k, nsmul_eq_mul,
      ← Finset.mul_sum, h_sum_K2NonK, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    ring
  rw [hsum_prod] at h2sum
  linear_combination h2sum / 2

end Lib.HilbertGalois.LCO
