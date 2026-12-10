module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP53
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP59
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP62
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP64Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP64Aux2
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_twisted_E23_subB {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_lt : k < d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (hk_even : Even k)
    (hχ1 : localQuadCharVal F d w hwσ t = 1)
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (hΔ_nsw : ¬ IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ₀
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ₀ * σ_loc q.out)) =
    2 * (∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2)) +
      (if k = d_Δ then 0
       else 2 * localQuadCharVal F d w hwσ t *
         ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2)) := by
  intro v σ_loc K_w Z_γ c_Δ
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  obtain ⟨π, ϖ, hπv, hπσ, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  let m_t := k / 2
  have hm_t_2 : 2 * m_t = k := by obtain ⟨s, rfl⟩ := hk_even; dsimp only [m_t]; omega
  have hΔ_lt : Valued.v Δ < Valued.v (t ^ 2 - Δ) := by
    rw [hΔ_v, hdet_v]; exact WithZero.exp_lt_exp.mpr (by omega)
  have ht2_v : Valued.v (t ^ 2) = WithZero.exp (-(k : ℤ)) := by
    rw [show t ^ 2 = (t ^ 2 - Δ) + Δ by ring, Valued.v.map_add_of_distinct_val hΔ_lt.ne',
      max_eq_left hΔ_lt.le, hdet_v]
  have ht_ne : t ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(k : ℤ)) (by simpa [h0] using ht2_v.symm)
  have ht_v : Valued.v t = WithZero.exp (-(m_t : ℤ)) := by
    obtain ⟨rt, hrt⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ht_ne)
    rw [map_pow, ← hrt, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at ht2_v
    have hlog := congrArg Multiplicative.toAdd ht2_v
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hrt, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hrat_lt : Valued.v (Δ / t ^ 2) < 1 := by
    rw [map_div₀, hΔ_v, ht2_v]
    rw [← WithZero.exp_sub, WithZero.exp_lt_one_iff]; omega
  have hr1_lt : Valued.v ((1 : New.LocField v) ^ 2 - (1 - Δ / t ^ 2)) < Valued.v (4 : New.LocField v) := by
    rw [one_pow, show 1 - (1 - Δ / t ^ 2) = Δ / t ^ 2 by ring,
      show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    exact hrat_lt
  obtain ⟨r₁, hr₁_sq, hr₁_near⟩ := hensel_sq_locField v (x₀ := (1 : New.LocInt v)) (by simp) hr1_lt
  have hr₁_v : Valued.v r₁ = 1 := by
    have hsub1 : Valued.v (r₁ - 1) < 1 := by simpa [h2v] using hr₁_near
    rw [show r₁ = 1 + (r₁ - 1) by ring, Valued.v.map_add_of_distinct_val (by simpa using hsub1.ne'),
      Valuation.map_one, max_eq_left (by simpa using hsub1.le)]
  have h1r₁_lt : Valued.v ((1 + r₁) / 2 - 1) < 1 := by
    have hsub1 : Valued.v (r₁ - 1) < 1 := by simpa [h2v] using hr₁_near
    rw [show (1 + r₁) / 2 - 1 = (r₁ - 1) / 2 by ring, map_div₀, h2v, div_one]
    exact hsub1
  have hcr_lt : Valued.v ((1 : New.LocField v) ^ 2 - (1 + r₁) / 2) < Valued.v (4 : New.LocField v) := by
    rw [one_pow, show 1 - (1 + r₁) / 2 = -((1 + r₁) / 2 - 1) by ring, Valuation.map_neg,
      show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    exact h1r₁_lt
  obtain ⟨c_r, hc_r_sq, hc_r_near⟩ := hensel_sq_locField v (x₀ := (1 : New.LocInt v)) (by simp) hcr_lt
  have hc_r_v : Valued.v c_r = 1 := by
    have hsub1 : Valued.v (c_r - 1) < 1 := by simpa [h2v] using hc_r_near
    rw [show c_r = 1 + (c_r - 1) by ring, Valued.v.map_add_of_distinct_val (by simpa using hsub1.ne'),
      Valuation.map_one, max_eq_left (by simpa using hsub1.le)]
  have hc_r_ne : c_r ≠ 0 := Valued.v.zero_iff.not.mp (hc_r_v ▸ one_ne_zero)
  have hχ_t : localQuadChar F d w hwσ (Units.mk0 t ht_ne) = 1 := by
    simpa [localQuadCharVal, ht_ne] using hχ1
  have hq_norm : ∃ q : (New.LocField w)ˣ, ι t = (q : New.LocField w) * σ q := by
    by_contra! hnot
    have hneg1 : localQuadChar F d w hwσ (Units.mk0 t ht_ne) = -1 := by
      simp only [localQuadChar]
      exact ite_eq_right_iff.mpr fun ⟨y, hy⟩ ↦ False.elim (hnot y (congrArg Units.val hy))
    rw [hneg1] at hχ_t; exact absurd hχ_t (by norm_num)
  obtain ⟨q, hq_eq⟩ := hq_norm
  have hq_v : Valued.v (q : New.LocField w) = WithZero.exp (-(m_t : ℤ)) := by
    have hsq : Valued.v (q : New.LocField w) ^ 2 = WithZero.exp (-(m_t : ℤ)) ^ 2 := by
      rw [sq, show Valued.v (q : New.LocField w) * Valued.v (q : New.LocField w) =
          Valued.v ((q : New.LocField w) * σ q) by rw [map_mul, hσv], ← hq_eq,
        v_locMap_ram_eq_sq w hram, ht_v]
    obtain ⟨rq, hrq⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr q.ne_zero)
    rw [← hrq, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hrq, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  let a₀ : New.LocField w := (q : New.LocField w) * ι c_r
  let b₀ : New.LocField w := (2 * σ (q : New.LocField w) * ι c_r)⁻¹
  have h2_ne_w : (2 : New.LocField w) ≠ 0 := by norm_num
  have hσq_ne : σ (q : New.LocField w) ≠ 0 := map_zero σ ▸ σ.injective.ne q.ne_zero
  have hιc_ne : ι c_r ≠ 0 := map_zero ι ▸ ι.injective.ne hc_r_ne
  have hb₀_den_ne : 2 * σ (q : New.LocField w) * ι c_r ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2_ne_w hσq_ne) hιc_ne
  have hγ'_mat_det : a₀ ^ 2 - b₀ ^ 2 * ι Δ ≠ 0 := by
    have heq : (a₀ ^ 2 - b₀ ^ 2 * ι Δ) * (4 * (σ (q : New.LocField w)) ^ 2 * (ι c_r) ^ 2) =
        ι (t ^ 2 * (1 + r₁) ^ 2 - Δ) := by
      have hb_canc : b₀ ^ 2 * (4 * (σ (q : New.LocField w)) ^ 2 * (ι c_r) ^ 2) = 1 := by
        dsimp only [b₀]
        rw [show 4 * (σ (q : New.LocField w)) ^ 2 * (ι c_r) ^ 2 =
              (2 * σ (q : New.LocField w) * ι c_r) ^ 2 by ring,
          inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hb₀_den_ne)]
      calc (a₀ ^ 2 - b₀ ^ 2 * ι Δ) * (4 * (σ (q : New.LocField w)) ^ 2 * (ι c_r) ^ 2)
          = a₀ ^ 2 * (4 * (σ (q : New.LocField w)) ^ 2 * (ι c_r) ^ 2) -
              (b₀ ^ 2 * (4 * (σ (q : New.LocField w)) ^ 2 * (ι c_r) ^ 2)) * ι Δ := by ring
        _ = 4 * ((q : New.LocField w) * σ (q : New.LocField w)) ^ 2 * (ι (c_r ^ 2)) ^ 2 - ι Δ := by
            rw [hb_canc, one_mul]; dsimp only [a₀]; rw [map_pow]; ring
        _ = 4 * ι t ^ 2 * ι ((1 + r₁) / 2) ^ 2 - ι Δ := by rw [← hq_eq, hc_r_sq]
        _ = ι (t ^ 2 * (1 + r₁) ^ 2 - Δ) := by
            simp only [map_sub, map_mul, map_pow, map_div₀, map_add, map_one, map_ofNat]; ring
    have hrhs_ne : t ^ 2 * (1 + r₁) ^ 2 - Δ ≠ 0 := by
      intro h0
      have hr₁_eq : (1 + r₁) ^ 2 = Δ / t ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 ht_ne) (by linear_combination h0)
      have hsub : Valued.v ((1 + r₁) / 2 - 1) < 1 := h1r₁_lt
      have hv2 : Valued.v (1 + r₁) = 1 := by
        have heq' : 1 + r₁ = 2 + 2 * ((1 + r₁) / 2 - 1) := by ring
        have hlt' : Valued.v (2 * ((1 + r₁) / 2 - 1)) < Valued.v (2 : New.LocField v) := by
          rw [map_mul, h2v, one_mul]; exact hsub
        rw [heq', Valued.v.map_add_of_distinct_val hlt'.ne', max_eq_left hlt'.le, h2v]
      have h1 : Valued.v ((1 + r₁) ^ 2) = 1 := by rw [map_pow, hv2, one_pow]
      rw [hr₁_eq] at h1
      exact hrat_lt.ne h1
    intro h0
    rw [h0, zero_mul] at heq
    exact hrhs_ne (ι.injective (by rw [← heq, map_zero]))
  let γ₀' : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' !![a₀, b₀ * ι Δ; b₀, a₀] (by
      rw [Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.mpr (fun h0 ↦ hγ'_mat_det (by linear_combination h0)))
  have hnorm₀' : ι_loc δ₀ = γ₀' * σ_loc γ₀' := by
    apply Units.ext
    have hσa₀ : σ a₀ = σ (q : New.LocField w) * ι c_r := by
      dsimp only [a₀]; rw [map_mul, locMap_gal_comp_incl]
    have hσb₀ : σ b₀ = (2 * (q : New.LocField w) * ι c_r)⁻¹ := by
      dsimp only [b₀]; rw [map_inv₀, map_mul, map_mul, map_ofNat, locMap_gal_comp_incl,
        locMap_gal_sq hσ w hwσ]
    have haσa : a₀ * σ a₀ = ι (t * (1 + r₁) / 2) := by
      rw [hσa₀]
      calc (q : New.LocField w) * ι c_r * (σ (q : New.LocField w) * ι c_r)
          = ((q : New.LocField w) * σ (q : New.LocField w)) * ι (c_r ^ 2) := by rw [map_pow]; ring
        _ = ι t * ι ((1 + r₁) / 2) := by rw [← hq_eq, hc_r_sq]
        _ = _ := by rw [← map_mul]; congr 1; ring
    have hbσb : b₀ * σ b₀ * ι Δ = ι (t * (1 - r₁) / 2) := by
      rw [hσb₀]
      have heq_f : Δ / (4 * t * ((1 + r₁) / 2)) = t * (1 - r₁) / 2 := by
        have h1r1 : 1 + r₁ ≠ 0 := by
          intro h0; have hlt := h1r₁_lt; rw [h0, zero_div, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
          exact lt_irrefl 1 hlt
        have hΔr : Δ = t ^ 2 * (1 - r₁ ^ 2) := by
          have : r₁ ^ 2 = 1 - Δ / t ^ 2 := hr₁_sq
          field_simp [ht_ne] at this ⊢; linear_combination this
        rw [hΔr]; field_simp [ht_ne, h1r1]; ring
      calc (2 * σ (q : New.LocField w) * ι c_r)⁻¹ * (2 * (q : New.LocField w) * ι c_r)⁻¹ * ι Δ
          = ι Δ / (4 * ((q : New.LocField w) * σ (q : New.LocField w)) * ι (c_r ^ 2)) := by
              rw [map_pow]; field_simp [hb₀_den_ne, hq_eq, hιc_ne, q.ne_zero, hσq_ne]; ring
        _ = ι (Δ / (4 * t * ((1 + r₁) / 2))) := by
              rw [← hq_eq, hc_r_sq]; simp only [map_div₀, map_mul, map_ofNat]
        _ = ι (t * (1 - r₁) / 2) := by rw [heq_f]
    have h00_eq : a₀ * σ a₀ + b₀ * σ b₀ * ι Δ = ι t := by
      rw [haσa, hbσb, ← map_add]; congr 1; ring
    have h10_eq : b₀ * σ a₀ + a₀ * σ b₀ = 1 := by
      rw [hσa₀, hσb₀]
      dsimp only [a₀, b₀]
      field_simp [hσq_ne, hιc_ne, q.ne_zero]
      ring
    have hι_δ₀ : (ι_loc δ₀).1 = !![ι t, ι Δ; 1, ι t] := by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [ι_loc, hδ₀]
    have hγ₀'_val : γ₀'.1 = !![a₀, b₀ * ι Δ; b₀, a₀] := rfl
    have hσ_γ₀' : (σ_loc γ₀').1 = !![σ a₀, σ (b₀ * ι Δ); σ b₀, σ a₀] := by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl
    rw [Units.val_mul, hι_δ₀, hγ₀'_val, hσ_γ₀', ← Matrix.ext_iff, Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -h00_eq
    · rw [map_mul, locMap_gal_comp_incl]
      have h1 : (b₀ * σ a₀ + a₀ * σ b₀) * ι Δ = ι Δ := by rw [h10_eq, one_mul]
      linear_combination -h1
    · exact h10_eq.symm
    · rw [map_mul, locMap_gal_comp_incl]
      linear_combination -h00_eq
  obtain ⟨H, hH_conj, hH_comm⟩ :=
    elliptic_twisted_canon_conj hd hd8 hσ w hwσ hram δ₀ hδ₀ γ₀ γ₀' hnorm₀ hnorm₀' hΔ_nsw
  rw [twistedOrbital_hilbert90_conj_eq hd hd8 hσ w hwσ hram hΔ_ns hΔ_v δ₀ hδ₀ γ₀ γ₀' H
    hnorm₀ hnorm₀' hH_conj hH_comm (matBallFn w k) (fun g k₁ k₂ hk₁ hk₂ ↦ matBallFn_biinv w k g k₁ k₂ hk₁ hk₂)]
  let u_r : New.LocField v := 2 * t * c_r ^ 2
  have ha₀_eq : a₀ = b₀ * (ι u_r + ι 0 * (π : New.LocField w)) := by
    rw [map_zero, zero_mul, add_zero]
    dsimp only [a₀, b₀, u_r]
    rw [map_mul, map_mul, map_ofNat, map_pow]
    field_simp [hσq_ne, hιc_ne]
    exact hq_eq.symm
  have hu_r_v : Valued.v u_r = WithZero.exp (-(m_t : ℤ)) := by
    dsimp only [u_r]
    rw [map_mul, map_mul, h2v, one_mul, ht_v, map_pow, hc_r_v, one_pow, mul_one]
  have hb₀_v : Valued.v b₀ = WithZero.exp (m_t : ℤ) := by
    dsimp only [b₀]
    rw [map_inv₀, map_mul, map_mul, show Valued.v (2 : New.LocField w) = 1 from v_two_eq_one_w hd8 w hram,
      one_mul, hσv, hq_v, v_locMap_ram_eq_sq w hram, hc_r_v, one_pow, mul_one, ← WithZero.exp_neg, neg_neg]
  have ha₀_v : Valued.v a₀ = WithZero.exp (-(m_t : ℤ)) := by
    dsimp only [a₀]
    rw [map_mul, hq_v, v_locMap_ram_eq_sq w hram, hc_r_v, one_pow, mul_one]
  have ha₀_le : Valued.v a₀ ≤ 1 := ha₀_v.le.trans (WithZero.exp_le_one_iff.mpr (by omega))
  have hγ'_mat : γ₀'.1 = !![a₀, b₀ * ι Δ; b₀, a₀] := rfl
  have hγ'_det : Valued.v (γ₀'.det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
    have hι_det : (ι_loc δ₀).det = γ₀'.det * Units.map σ.toMonoidHom γ₀'.det := by
      have hd_eq := congrArg Matrix.GeneralLinearGroup.det hnorm₀'
      simpa [ι_loc, σ_loc, Matrix.GeneralLinearGroup.map_det, ι, σ] using hd_eq
    have hsq : Valued.v (γ₀'.det : New.LocField w) ^ 2 = WithZero.exp (-(k : ℤ)) ^ 2 := by
      have h1 := congrArg (fun u : (New.LocField w)ˣ ↦ Valued.v (u : New.LocField w)) hι_det
      rw [Units.val_mul, map_mul] at h1
      change Valued.v ((ι_loc δ₀).det : New.LocField w) =
          Valued.v (γ₀'.det : New.LocField w) * Valued.v (σ (γ₀'.det : New.LocField w)) at h1
      rw [hσv, ← sq] at h1
      have hδ_det : Valued.v (δ₀.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
        change Valued.v δ₀.1.det = _; rw [hδ₀, Matrix.det_fin_two_of, mul_one, ← sq]; exact hdet_v
      rw [← h1, show Valued.v ((ι_loc δ₀).det : New.LocField w) = Valued.v (δ₀.det : New.LocField v) ^ 2 from by
        simpa [ι_loc, Matrix.GeneralLinearGroup.map_det] using v_locMap_ram_eq_sq w hram (δ₀.det : New.LocField v), hδ_det]
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr γ₀'.det.ne_zero)
    rw [← hr, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hr, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have himpossible : ∀ (ℓ_tot : ℤ) (z : New.LocField w), (m_t : ℤ) ≤ ℓ_tot →
      Valued.v z ≤ WithZero.exp (-(m_t : ℤ)) →
      Valued.v (b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z)) ≤ WithZero.exp (-ℓ_tot) →
      ℓ_tot ≤ ((m_t + (2 * d_Δ - k) : ℕ) : ℤ) := fun ℓ_tot z hℓ_lo hz_le hval ↦
    elliptic_E23_subB_impossible hd hd8 hσ w hwσ hram k d_Δ m_t hm_t_2 hk_lt hΔ_ne hΔ_ns hΔ_v
      hπv hπσ hϖv hϖ h2v γ₀' hγ'_mat ha₀_eq hu_r_v hb₀_v ℓ_tot z hℓ_lo hz_le hval
  rw [elliptic_w_Lmin_sum_eq hd hd8 hσ w hwσ hram k d_Δ m_t (2 * d_Δ - k) hΔ_ns hΔ_v δ₀ hδ₀ γ₀' hnorm₀'
    hπv hπσ hϖ hγ'_mat ha₀_le hb₀_v hγ'_det himpossible]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (Nat.card {z' : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) *
            σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) +
          a₀ * (σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) -
            (π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) ≤
          WithZero.exp (-((m_t + j : ℕ) : ℤ))} : ℂ))]
  have hf_card (j : ℕ) (hj : j < 2 * d_Δ - k + 1) :
      (Nat.card {z' : locIntBallSubgroup w 0 ⧸
          (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
          Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) *
              σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) +
            a₀ * (σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) -
              (π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) ≤
            WithZero.exp (-((m_t + j : ℕ) : ℤ))} : ℂ) =
        if j ≤ k then (v.q : ℂ) ^ (j / 2)
        else (v.q : ℂ) ^ ((m_t + (j + 1) / 2) / 2) :=
    elliptic_E23_subB_card hd hd8 hσ w hwσ hram k d_Δ m_t hm_t_2 hk_lt hΔ_v hπv hπσ hϖv hϖ
      h2v γ₀' hγ'_mat ha₀_eq hu_r_v hb₀_v ha₀_le j hj
  have hsum_congr :
      ∑ j ∈ Finset.range (2 * d_Δ - k + 1),
        (Nat.card {z' : locIntBallSubgroup w 0 ⧸
            (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
            Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) *
                σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) +
              a₀ * (σ ((π : New.LocField w) ^ (m_t : ℤ) * z'.out.1) -
                (π : New.LocField w) ^ (m_t : ℤ) * z'.out.1)) ≤
              WithZero.exp (-((m_t + j : ℕ) : ℤ))} : ℂ) =
      ∑ j ∈ Finset.range (k + 1), (v.q : ℂ) ^ (j / 2) +
      ∑ j ∈ Finset.Icc (k + 1) (2 * d_Δ - k), (v.q : ℂ) ^ ((m_t + (j + 1) / 2) / 2) := by
    have hsplit : Finset.range (2 * d_Δ - k + 1) =
        Finset.range (k + 1) ∪ Finset.Icc (k + 1) (2 * d_Δ - k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (2 * d_Δ - k)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [hf_card j (by omega), ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j ≤ k) h]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [hf_card j (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hpair_sum :
      ∑ j ∈ Finset.Icc (k + 1) (2 * d_Δ - k), (v.q : ℂ) ^ ((m_t + (j + 1) / 2) / 2) =
      2 * ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2) := by
    have hbij : ∑ p ∈ (Finset.Icc (k + 1) d_Δ ×ˢ (Finset.univ : Finset (Fin 2))),
          (v.q : ℂ) ^ (p.1 / 2) =
        ∑ j ∈ Finset.Icc (k + 1) (2 * d_Δ - k), (v.q : ℂ) ^ ((m_t + (j + 1) / 2) / 2) := by
      refine Finset.sum_nbij' (fun p ↦ 2 * (p.1 - m_t) - 1 + p.2.val)
        (fun j ↦ (m_t + (j + 1) / 2, ⟨(j + 1) % 2, Nat.mod_lt _ (by omega)⟩))
        (fun p hp ↦ ?_) (fun j hj ↦ ?_) (fun p hp ↦ ?_) (fun j hj ↦ ?_) (fun p hp ↦ ?_)
      · rw [Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]; have := p.2.isLt; omega
      · rw [Finset.mem_Icc] at hj
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_univ _⟩
      · rw [Finset.mem_product, Finset.mem_Icc] at hp
        ext <;> dsimp only <;> have := p.2.isLt <;> omega
      · rw [Finset.mem_Icc] at hj
        change 2 * (m_t + (j + 1) / 2 - m_t) - 1 + (j + 1) % 2 = j
        omega
      · rw [Finset.mem_product, Finset.mem_Icc] at hp
        congr 2; have := p.2.isLt; omega
    rw [← hbij, Finset.sum_product]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_congr, hpair_sum, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hχ1, mul_one]
  have hrhs_split : ∑ m ∈ Finset.range (d_Δ + 1), (v.q : ℂ) ^ (m / 2) =
      ∑ m ∈ Finset.range (k + 1), (v.q : ℂ) ^ (m / 2) +
      ∑ m ∈ Finset.Icc (k + 1) d_Δ, (v.q : ℂ) ^ (m / 2) := by
    have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) d_Δ) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr (by ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [hrhs_split]; ring

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
