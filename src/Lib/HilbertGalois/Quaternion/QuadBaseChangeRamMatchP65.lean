module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP53
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP59
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP60
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP62
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP65Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP65Aux2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP65Aux3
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

lemma elliptic_twisted_E23_subC {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_lt : k < d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (hk_even : Even k) (hχm1 : localQuadCharVal F d w hwσ t = -1)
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
  have h2w : Valued.v (2 : New.LocField w) = 1 := v_two_eq_one_w hd8 w hram
  have h2_ne_w : (2 : New.LocField w) ≠ 0 := by norm_num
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
  let t_u : New.LocField v := t * (ϖ : New.LocField v) ^ (-(m_t : ℤ))
  let u_Δ : New.LocField v := Δ * (ϖ : New.LocField v) ^ (-(d_Δ : ℤ))
  have ht_u_v : Valued.v t_u = 1 := by
    dsimp only [t_u]
    rw [map_mul, ht_v, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
      show (-(m_t : ℤ)) • (-1 : ℤ) = (m_t : ℤ) by simp, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have hu_Δ_v : Valued.v u_Δ = 1 := by
    dsimp only [u_Δ]
    rw [map_mul, hΔ_v, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
      show (-(d_Δ : ℤ)) • (-1 : ℤ) = (d_Δ : ℤ) by simp, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have ht_u_ne : t_u ≠ 0 := Valued.v.zero_iff.not.mp (ht_u_v ▸ one_ne_zero)
  have hu_Δ_ne : u_Δ ≠ 0 := Valued.v.zero_iff.not.mp (hu_Δ_v ▸ one_ne_zero)
  have ht_eq : t = (ϖ : New.LocField v) ^ (m_t : ℤ) * t_u := by
    dsimp only [t_u]; rw [mul_left_comm, ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have hΔ_eq_u : Δ = (ϖ : New.LocField v) ^ (d_Δ : ℤ) * u_Δ := by
    dsimp only [u_Δ]; rw [mul_left_comm, ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero, mul_one]
  have hχ_ϖ_pow : ∀ n : ℤ, localQuadChar F d w hwσ (ϖ ^ n) = 1 := fun n ↦ by
    simp only [localQuadChar]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨π ^ n, Units.ext (by
      change ι ((ϖ ^ n : (New.LocField v)ˣ).1) =
        (π ^ n : (New.LocField w)ˣ).1 * σ ((π ^ n : (New.LocField w)ˣ).1)
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hϖ, mul_zpow])⟩ h
  let tu_u : (New.LocField v)ˣ := Units.mk0 t_u ht_u_ne
  let uΔ_u : (New.LocField v)ˣ := Units.mk0 u_Δ hu_Δ_ne
  have hχ_tu : localQuadChar F d w hwσ tu_u = -1 := by
    have hmul := localQuadChar_mul hd hd8 hσ w hwσ hram (ϖ ^ (m_t : ℤ)) tu_u
    have heq : ϖ ^ (m_t : ℤ) * tu_u = Units.mk0 t ht_ne := by
      apply Units.ext; change (ϖ : New.LocField v) ^ (m_t : ℤ) * t_u = t; exact ht_eq.symm
    have hχ_t : localQuadChar F d w hwσ (Units.mk0 t ht_ne) = -1 := by
      simpa [localQuadCharVal, ht_ne] using hχm1
    rw [heq, hχ_t, hχ_ϖ_pow, one_mul] at hmul
    exact hmul.symm
  have htu_res_ns : ¬ IsSquare (IsLocalRing.residue (New.LocInt v) ⟨t_u, ht_u_v.le⟩) := fun hsq ↦ by
    have h1 := (localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram tu_u ht_u_v).mpr hsq
    rw [hχ_tu] at h1
    exact absurd h1 (by norm_num)
  have htu_res_ne : IsLocalRing.residue (New.LocInt v) ⟨t_u, ht_u_v.le⟩ ≠ 0 := fun h0 ↦
    ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)).ne ht_u_v
  have huΔ_res_ne : IsLocalRing.residue (New.LocInt v) ⟨u_Δ, hu_Δ_v.le⟩ ≠ 0 := fun h0 ↦
    ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)).ne hu_Δ_v
  let r_Δ := d_Δ - k
  have hr_Δ_ge : 1 ≤ r_Δ := by omega
  let Δ' : New.LocField v := (ϖ : New.LocField v) ^ (r_Δ : ℤ) * u_Δ
  have hΔ_from_Δ' : Δ = (ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ) * Δ' := by
    dsimp only [Δ']
    have hpow_d : (ϖ : New.LocField v) ^ (d_Δ : ℤ) =
        (ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ) * (ϖ : New.LocField v) ^ (r_Δ : ℤ) := by
      rw [← zpow_add₀ ϖ.ne_zero]; congr 1; omega
    calc Δ = (ϖ : New.LocField v) ^ (d_Δ : ℤ) * u_Δ := hΔ_eq_u
      _ = ((ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ) * (ϖ : New.LocField v) ^ (r_Δ : ℤ)) * u_Δ := by rw [hpow_d]
      _ = _ := mul_assoc _ _ _
  let L_min := d_Δ - m_t
  have hL_min_eq : L_min = m_t + r_Δ := by dsimp only [L_min, r_Δ]; omega
  have hπ_norm_pow : ∀ n : ℤ,
      ((σ (π : New.LocField w)) ^ (-n) * (π : New.LocField w) ^ (-n)) =
        ι ((ϖ : New.LocField v) ^ (-n)) := fun n ↦ by
    calc (σ (π : New.LocField w)) ^ (-n) * (π : New.LocField w) ^ (-n)
        = (σ (π : New.LocField w) * (π : New.LocField w)) ^ (-n) := (mul_zpow _ _ _).symm
      _ = (ι (ϖ : New.LocField v)) ^ (-n) := by rw [hϖ, mul_comm]
      _ = ι ((ϖ : New.LocField v) ^ (-n)) := (map_zpow₀ ι _ _).symm
  have hconstr : ∃ a' b' : New.LocField w,
      Valued.v a' ≤ 1 ∧ Valued.v b' = WithZero.exp (r_Δ : ℤ) ∧ b' ≠ 0 ∧
      a' * σ a' + b' * σ b' * ι Δ' = ι t_u ∧
      b' * σ a' + a' * σ b' = 1 ∧
      (Odd r_Δ → ∃ a₀_u u₂ : New.LocField v,
        Valued.v a₀_u = 1 ∧ Valued.v u₂ = 1 ∧ u₂ ≠ 0 ∧
        b' * σ b' = ι ((4 * a₀_u ^ 2)⁻¹ + u₂ ^ 2 * (ϖ : New.LocField v) ^ (-(r_Δ : ℤ))) ∧
        ∀ hle : Valued.v u₂ ≤ 1, IsLocalRing.residue (New.LocInt v) ⟨u₂, hle⟩ ≠ 0) := by
    rcases Nat.even_or_odd r_Δ with he | ho
    · obtain ⟨s, hs_eq⟩ := he
      obtain ⟨a', b', ha'_le, hb'_v, hb'_ne, heq00', heq10'⟩ :=
        elliptic_E23_subC_constr_even hd hd8 hσ w hwσ hram m_t d_Δ hΔ_ns hπv hπσ hϖv hϖ h2v h2w h2_ne_w
          t_u u_Δ ht_u_v hu_Δ_v hu_Δ_ne tu_u uΔ_u rfl rfl hχ_tu huΔ_res_ne r_Δ hr_Δ_ge Δ' rfl
          hΔ_eq_u s (by omega) (by omega)
      exact ⟨a', b', ha'_le, hb'_v, hb'_ne, heq00', heq10',
        fun hodd ↦ False.elim ((Nat.not_odd_iff_even.mpr ⟨s, hs_eq⟩) hodd)⟩
    · obtain ⟨s, hs_eq⟩ := ho
      obtain ⟨a', b', ha'_le, hb'_v, hb'_ne, heq00', heq10', hodd⟩ :=
        elliptic_E23_subC_constr_odd hd hd8 hσ w hwσ hram m_t d_Δ hΔ_nsw hπv hπσ hϖv hϖ h2v
          t_u u_Δ ht_u_v hu_Δ_v hu_Δ_ne htu_res_ns htu_res_ne huΔ_res_ne r_Δ Δ' rfl
          hΔ_eq_u s (by omega) (by omega)
      exact ⟨a', b', ha'_le, hb'_v, hb'_ne, heq00', heq10', fun _ ↦ hodd⟩
  obtain ⟨a', b', ha'_le, hb'_v, hb'_ne, heq00', heq10', hodd_info⟩ := hconstr
  let a₀ : New.LocField w := (π : New.LocField w) ^ (m_t : ℤ) * a'
  let b₀ : New.LocField w := (σ (π : New.LocField w)) ^ (-(m_t : ℤ)) * b'
  have hσ_sp : σ (π : New.LocField w) ≠ 0 := map_zero σ ▸ σ.injective.ne π.ne_zero
  have hb₀_ne : b₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hσ_sp) hb'_ne
  have ha₀_le : Valued.v a₀ ≤ 1 := by
    dsimp only [a₀]
    rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul, show (m_t : ℤ) • (-1 : ℤ) = -(m_t : ℤ) by simp]
    calc WithZero.exp (-(m_t : ℤ)) * Valued.v a' ≤ 1 * 1 :=
          mul_le_mul (WithZero.exp_le_one_iff.mpr (by omega)) ha'_le zero_le zero_le_one
      _ = 1 := one_mul 1
  have hb₀_v : Valued.v b₀ = WithZero.exp (L_min : ℤ) := by
    dsimp only [b₀]
    rw [map_mul, map_zpow₀, hσv, hπv, ← WithZero.exp_zsmul,
      show (-(m_t : ℤ)) • (-1 : ℤ) = (m_t : ℤ) by simp, hb'_v, ← WithZero.exp_add]
    congr 1; omega
  have haσa₀ : a₀ * σ a₀ = ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) * (a' * σ a') := by
    dsimp only [a₀]
    rw [map_mul, map_zpow₀]
    calc (π : New.LocField w) ^ (m_t : ℤ) * a' * ((σ (π : New.LocField w)) ^ (m_t : ℤ) * σ a')
        = ((π : New.LocField w) * σ (π : New.LocField w)) ^ (m_t : ℤ) * (a' * σ a') := by
            rw [mul_zpow]; ring
      _ = ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) * (a' * σ a') := by rw [← hϖ, map_zpow₀]
  have hbσb₀ : b₀ * σ b₀ = ι ((ϖ : New.LocField v) ^ (-(m_t : ℤ))) * (b' * σ b') := by
    dsimp only [b₀]
    rw [map_mul, map_zpow₀, locMap_gal_sq hσ w hwσ]
    calc (σ (π : New.LocField w)) ^ (-(m_t : ℤ)) * b' * ((π : New.LocField w) ^ (-(m_t : ℤ)) * σ b')
        = ((σ (π : New.LocField w)) ^ (-(m_t : ℤ)) * (π : New.LocField w) ^ (-(m_t : ℤ))) *
            (b' * σ b') := by ring
      _ = ι ((ϖ : New.LocField v) ^ (-(m_t : ℤ))) * (b' * σ b') := by rw [hπ_norm_pow]
  have haσb₀ : b₀ * σ a₀ + a₀ * σ b₀ = 1 := by
    have h1 : (σ (π : New.LocField w)) ^ (-(m_t : ℤ)) * (σ (π : New.LocField w)) ^ (m_t : ℤ) = 1 := by
      rw [← zpow_add₀ hσ_sp, neg_add_cancel, zpow_zero]
    have h2 : (π : New.LocField w) ^ (m_t : ℤ) * (π : New.LocField w) ^ (-(m_t : ℤ)) = 1 := by
      rw [← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero]
    dsimp only [a₀, b₀]
    rw [map_mul, map_mul, map_zpow₀, map_zpow₀, locMap_gal_sq hσ w hwσ]
    calc (σ (π : New.LocField w)) ^ (-(m_t : ℤ)) * b' * ((σ (π : New.LocField w)) ^ (m_t : ℤ) * σ a') +
          (π : New.LocField w) ^ (m_t : ℤ) * a' * ((π : New.LocField w) ^ (-(m_t : ℤ)) * σ b')
        = ((σ (π : New.LocField w)) ^ (-(m_t : ℤ)) * (σ (π : New.LocField w)) ^ (m_t : ℤ)) *
            (b' * σ a') +
          ((π : New.LocField w) ^ (m_t : ℤ) * (π : New.LocField w) ^ (-(m_t : ℤ))) *
            (a' * σ b') := by ring
      _ = b' * σ a' + a' * σ b' := by rw [h1, h2, one_mul, one_mul]
      _ = 1 := heq10'
  have heq00 : a₀ * σ a₀ + b₀ * σ b₀ * ι Δ = ι t := by
    rw [haσa₀, hbσb₀, hΔ_from_Δ', ht_eq,
      map_mul ι ((ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ)) Δ',
      map_mul ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) t_u]
    have hpow_Δ : ι ((ϖ : New.LocField v) ^ (-(m_t : ℤ))) * ι ((ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ)) =
        ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) := by
      rw [← map_mul, ← zpow_add₀ ϖ.ne_zero]; congr 2; omega
    calc ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) * (a' * σ a') +
          ι ((ϖ : New.LocField v) ^ (-(m_t : ℤ))) * (b' * σ b') *
            (ι ((ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ)) * ι Δ')
        = ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) * (a' * σ a') +
          (ι ((ϖ : New.LocField v) ^ (-(m_t : ℤ))) * ι ((ϖ : New.LocField v) ^ ((2 * m_t : ℕ) : ℤ))) *
            (b' * σ b' * ι Δ') := by ring
      _ = ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) * (a' * σ a' + b' * σ b' * ι Δ') := by rw [hpow_Δ]; ring
      _ = ι ((ϖ : New.LocField v) ^ (m_t : ℤ)) * ι t_u := by rw [heq00']
  have hγ'_mat_det : a₀ ^ 2 - b₀ ^ 2 * ι Δ ≠ 0 := by
    intro h0
    have haσ_det : (a₀ ^ 2 - b₀ ^ 2 * ι Δ) * (σ a₀ ^ 2 - σ b₀ ^ 2 * ι Δ) = ι (t ^ 2 - Δ) := by
      have h1 : (a₀ * σ a₀ + b₀ * σ b₀ * ι Δ) ^ 2 - (b₀ * σ a₀ + a₀ * σ b₀) ^ 2 * ι Δ =
          (a₀ ^ 2 - b₀ ^ 2 * ι Δ) * (σ a₀ ^ 2 - σ b₀ ^ 2 * ι Δ) := by ring
      rw [← h1, heq00, haσb₀, one_pow, one_mul, map_sub, map_pow]
    rw [h0, zero_mul] at haσ_det
    exact (Valued.v.zero_iff.not.mp (hdet_v ▸ WithZero.exp_ne_zero))
      (ι.injective (by rw [← haσ_det, map_zero]))
  let γ₀' : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' !![a₀, b₀ * ι Δ; b₀, a₀] (by
      rw [Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.mpr (fun h0 ↦ hγ'_mat_det (by linear_combination h0)))
  have hnorm₀' : ι_loc δ₀ = γ₀' * σ_loc γ₀' := by
    apply Units.ext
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
    · linear_combination -heq00
    · rw [map_mul, locMap_gal_comp_incl]
      have h1 : (b₀ * σ a₀ + a₀ * σ b₀) * ι Δ = ι Δ := by rw [haσb₀, one_mul]
      linear_combination -h1
    · exact haσb₀.symm
    · rw [map_mul, locMap_gal_comp_incl]
      linear_combination -heq00
  obtain ⟨H, hH_conj, hH_comm⟩ :=
    elliptic_twisted_canon_conj hd hd8 hσ w hwσ hram δ₀ hδ₀ γ₀ γ₀' hnorm₀ hnorm₀' hΔ_nsw
  rw [twistedOrbital_hilbert90_conj_eq hd hd8 hσ w hwσ hram hΔ_ns hΔ_v δ₀ hδ₀ γ₀ γ₀' H
    hnorm₀ hnorm₀' hH_conj hH_comm (matBallFn w k) (fun g k₁ k₂ hk₁ hk₂ ↦ matBallFn_biinv w k g k₁ k₂ hk₁ hk₂)]
  have hγ'_mat : γ₀'.1 = !![a₀, b₀ * ι Δ; b₀, a₀] := rfl
  obtain ⟨_, _, n_bF, u_r, w_i, hn_bF_ne, hn_bF, hu_r, ha₀_eq, hΔ_eq_n, _⟩ :=
    elliptic_norm_ab_eqs hd hd8 hσ w hwσ hram hπv hπσ hϖ hΔ_ns δ₀ hδ₀ γ₀' hnorm₀'
  have hnb_v : Valued.v n_bF = WithZero.exp (L_min : ℤ) := by
    have hsq : Valued.v n_bF ^ 2 = WithZero.exp (L_min : ℤ) ^ 2 := by
      rw [← v_locMap_ram_eq_sq w hram, ← hn_bF, show γ₀'.1 1 0 = b₀ from rfl, map_mul, hσv, hb₀_v, sq]
    obtain ⟨rn, hrn⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hn_bF_ne)
    rw [← hrn, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    rw [← hrn, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp; omega)
  have hnb_inv_v : Valued.v (n_bF⁻¹) = WithZero.exp (-(L_min : ℤ)) := by
    rw [map_inv₀, hnb_v, ← WithZero.exp_neg]
  have hu_r_v : Valued.v u_r = WithZero.exp (-(L_min : ℤ)) := by
    rw [hu_r, map_div₀, h2v, div_one, hnb_inv_v]
  have hϖw2_le : Valued.v ((ϖ : New.LocField v) * w_i ^ 2) ≤ WithZero.exp (-(d_Δ : ℤ)) := by
    rw [show (ϖ : New.LocField v) * w_i ^ 2 = t * n_bF⁻¹ - (n_bF⁻¹) ^ 2 / 4 - Δ by
      linear_combination hΔ_eq_n, sub_eq_add_neg, sub_eq_add_neg]
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
    · rw [map_mul, ht_v, hnb_inv_v, ← WithZero.exp_add, WithZero.exp_le_exp]; omega
    · rw [Valuation.map_neg, map_div₀, map_pow, hnb_inv_v,
        show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow, div_one]
      simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
    · rw [Valuation.map_neg, hΔ_v]
  have hw_i_le : Valued.v w_i ≤ WithZero.exp (-((d_Δ / 2 : ℕ) : ℤ)) := by
    by_cases hw0 : w_i = 0
    · simp [hw0]
    · obtain ⟨rw, hrw⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hw0)
      rw [map_mul, hϖv, map_pow, ← hrw] at hϖw2_le
      simp only [WithZero.exp] at hϖw2_le
      rw [← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_le_coe] at hϖw2_le
      have hlog := Multiplicative.toAdd_le.mpr hϖw2_le
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hrw, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by simp; omega)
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
  have himpossible : ∀ (ℓ_tot : ℤ) (z : New.LocField w), (L_min : ℤ) ≤ ℓ_tot →
      Valued.v z ≤ WithZero.exp (-(L_min : ℤ)) →
      Valued.v (b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z)) ≤ WithZero.exp (-ℓ_tot) →
      ℓ_tot ≤ ((L_min + k : ℕ) : ℤ) :=
    elliptic_E23_subC_impossible hd hd8 hσ w hwσ hram k d_Δ m_t r_Δ L_min hm_t_2 rfl hL_min_eq
      hk_lt hΔ_ne hΔ_ns hΔ_v hπv hπσ hϖv hϖ h2v ht_u_v htu_res_ns ht_eq γ₀' b' hγ'_mat
      hb₀_v hbσb₀ hodd_info hn_bF ha₀_eq hΔ_eq_n hnb_inv_v hϖw2_le hw_i_le
  rw [elliptic_w_Lmin_sum_eq hd hd8 hσ w hwσ hram k d_Δ L_min k hΔ_ns hΔ_v δ₀ hδ₀ γ₀' hnorm₀'
    hπv hπσ hϖ hγ'_mat ha₀_le hb₀_v hγ'_det himpossible]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (Nat.card {z' : locIntBallSubgroup w 0 ⧸
        (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
        Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) *
            σ ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)) +
          a₀ * (σ ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) -
            (π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)) ≤
          WithZero.exp (-((L_min + j : ℕ) : ℤ))} : ℂ))]
  have hsum_congr :
      ∑ j ∈ Finset.range (k + 1),
        (Nat.card {z' : locIntBallSubgroup w 0 ⧸
            (locIntBallSubgroup w (j : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
            Valued.v (b₀ * (ι Δ - ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) *
                σ ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)) +
              a₀ * (σ ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1) -
                (π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)) ≤
              WithZero.exp (-((L_min + j : ℕ) : ℤ))} : ℂ) =
      ∑ j ∈ Finset.range (k + 1), (v.q : ℂ) ^ (j / 2) :=
    Finset.sum_congr rfl fun j hj ↦
      elliptic_E23_subC_card hd hd8 hσ w hwσ hram k d_Δ L_min hk_lt hΔ_v
        hπv hπσ hϖv hϖ h2v γ₀' hγ'_mat ha₀_eq ha₀_le hb₀_v hu_r_v hw_i_le
        m_t hm_t_2 rfl j (Finset.mem_range.mp hj)
  rw [hsum_congr, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hχm1]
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
