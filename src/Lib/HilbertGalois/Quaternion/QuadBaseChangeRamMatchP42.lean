module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP41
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

lemma twSplit_Z_rep_same_raw {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (ε₀ ε₀' ε₁ ε₁' : Fin 2) (x₁ x₂ : New.LocField w) :
    DoubleCoset.mk (twistedCentralizer w hwσ γ) (New.localIntGL (Fin 2) w)
        (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁) =
      DoubleCoset.mk (twistedCentralizer w hwσ γ) (New.localIntGL (Fin 2) w)
        (glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂) ↔
      ∃ (_ : ε₀ = ε₀') (_ : ε₁ = ε₁')
        (m : ↥(twistedCentralizer w hwσ γ ⊓ New.localIntGL (Fin 2) w)),
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂) ≤ WithZero.exp (-(ε₀.val : ℤ)) := by
  let K_w := New.localIntGL (Fin 2) w
  let Z_γ := twistedCentralizer w hwσ γ
  change DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁) =
      DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂) ↔
      ∃ (_ : ε₀ = ε₀') (_ : ε₁ = ε₁') (m : ↥(Z_γ ⊓ K_w)),
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂) ≤ WithZero.exp (-(ε₀.val : ℤ))
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨z, hz, k, hk, heq⟩
    obtain ⟨d₀, d₁, hz_diag⟩ := twSplit_Zγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm z hz
    have hk_eq : k = (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹ * z⁻¹ *
        glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂ := by
      calc k = (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹ * z⁻¹ *
            (z * glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁ * k) := by group
        _ = (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹ * z⁻¹ *
            glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂ := by rw [heq]
    have hιd0 : ι d₀.1 ≠ 0 := fun h0 ↦ d₀.ne_zero (ι.injective (by rw [h0, map_zero]))
    have hιd1 : ι d₁.1 ≠ 0 := fun h0 ↦ d₁.ne_zero (ι.injective (by rw [h0, map_zero]))
    have hz_inv : z⁻¹.1 = Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹] := by
      have hD1 : Matrix.diagonal ![ι d₀.1, ι d₁.1] = !![ι d₀.1, 0; 0, ι d₁.1] := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      have hD2 : Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹] = !![(ι d₀.1)⁻¹, 0; 0, (ι d₁.1)⁻¹] := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      have hmul : z.1 * Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹] = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        dsimp only [ι] at hιd0 hιd1
        rw [hz_diag, hD1, hD2]
        exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
            mul_zero, add_zero, Matrix.one_apply_eq]; exact mul_inv_cancel₀ hιd0,
          by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
            mul_zero, zero_mul, add_zero, Matrix.one_apply_ne Fin.zero_ne_one]⟩,
          ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
            mul_zero, zero_mul, add_zero, Matrix.one_apply_ne Fin.zero_ne_one.symm],
          by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
            zero_mul, zero_add, Matrix.one_apply_eq]; exact mul_inv_cancel₀ hιd1⟩⟩
      calc (z⁻¹).1 = (z⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = (z⁻¹).1 * (z.1 * Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹]) := by rw [hmul]
        _ = (z⁻¹ * z).1 * Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹] := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹] := by
            rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hb1_inv : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹.1 =
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x₁ * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹] := by
      let B : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x₁ * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹]
      have hmul : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁).1 * B = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val]
             field_simp [π.ne_zero]; ring⟩,
          ⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero]⟩⟩
      calc ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹).1 =
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹).1 *
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁).1 * B) := by rw [hmul]
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁)⁻¹ *
            glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁).1 * B := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = B := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hk_entries : k.1 =
        !![(π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1)⁻¹ * (π : New.LocField w) ^ (ε₀'.val : ℤ),
           (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * ((ι d₀.1)⁻¹ * x₂ -
             (ι d₁.1)⁻¹ * (π : New.LocField w) ^ (-(ε₁.val : ℤ)) *
               (π : New.LocField w) ^ (ε₁'.val : ℤ) * x₁);
           0,
           (π : New.LocField w) ^ (-(ε₁.val : ℤ)) * (ι d₁.1)⁻¹ * (π : New.LocField w) ^ (ε₁'.val : ℤ)] := by
      have hD : Matrix.diagonal ![(ι d₀.1)⁻¹, (ι d₁.1)⁻¹] = !![(ι d₀.1)⁻¹, 0; 0, (ι d₁.1)⁻¹] := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      have hb2_mat : (glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂).1 =
          !![(π ^ ε₀'.val : (New.LocField w)ˣ).1, x₂; 0, (π ^ ε₁'.val : (New.LocField w)ˣ).1] := rfl
      rw [hk_eq, Units.val_mul, Units.val_mul, hb1_inv, hz_inv, hD, hb2_mat]
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast]; ring⟩,
        ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast]; ring⟩⟩
    have hk_int := (mem_localIntGL_iff_det w k).mp hk
    have h00_le := hk_int.1 0 0
    have h11_le := hk_int.1 1 1
    have h01_le := hk_int.1 0 1
    have hdet_k : Valued.v k.1.det = 1 := hk_int.2
    rw [hk_entries] at h00_le h11_le h01_le hdet_k
    change Valued.v _ ≤ 1 at h00_le h11_le h01_le
    change Valued.v (!![_, _; 0, _] : Matrix _ _ (New.LocField w)).det = 1 at hdet_k
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet_k
    have h00_eq : Valued.v ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1)⁻¹ *
        (π : New.LocField w) ^ (ε₀'.val : ℤ)) = 1 := le_antisymm h00_le (by
      by_contra! hlt
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11_le zero_le zero_lt_one).ne hdet_k)
    have h11_eq : Valued.v ((π : New.LocField w) ^ (-(ε₁.val : ℤ)) * (ι d₁.1)⁻¹ *
        (π : New.LocField w) ^ (ε₁'.val : ℤ)) = 1 := le_antisymm h11_le (by
      by_contra! hlt
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h00_le hlt zero_le zero_lt_one).ne hdet_k)
    have hparity (e e' : Fin 2) (u : (New.LocField (w.below F))ˣ)
        (heq : Valued.v ((π : New.LocField w) ^ (-(e.val : ℤ)) * (ι u.1)⁻¹ *
          (π : New.LocField w) ^ (e'.val : ℤ)) = 1) :
        e = e' ∧ Valued.v u.1 = 1 := by
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr u.ne_zero)
      rw [map_mul, map_mul, map_zpow₀, map_zpow₀, map_inv₀, hπv, v_locMap_ram_eq_sq w hram, ← hm,
        WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_inv, ← WithZero.coe_zpow,
        ← WithZero.coe_zpow, ← WithZero.coe_mul, ← WithZero.coe_mul, ← WithZero.coe_one,
        WithZero.coe_inj] at heq
      have hlog := congrArg Multiplicative.toAdd heq
      simp only [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul,
        nsmul_eq_mul, toAdd_one] at hlog
      have hpair : e = e' ∧ Multiplicative.toAdd m = 0 := by
        fin_cases e <;> fin_cases e' <;> simp at hlog <;> first | exact ⟨rfl, by simp [hlog]⟩ | omega
      exact ⟨hpair.1, by
        rw [← hm]
        change (m : WithZero (Multiplicative ℤ)) = (1 : Multiplicative ℤ)
        exact congrArg WithZero.coe (Multiplicative.toAdd.injective (by rw [hpair.2, toAdd_one]))⟩
    obtain ⟨rfl, hd₀_v⟩ := hparity ε₀ ε₀' d₀ h00_eq
    obtain ⟨rfl, hd₁_v⟩ := hparity ε₁ ε₁' d₁ h11_eq
    have hd₀_w : Valued.v (ι d₀.1) = 1 := by rw [v_locMap_ram_eq_sq w hram, hd₀_v, one_pow]
    have hd₁_w : Valued.v (ι d₁.1) = 1 := by rw [v_locMap_ram_eq_sq w hram, hd₁_v, one_pow]
    have hzK : z ∈ K_w := (mem_localIntGL_iff_det w z).mpr ⟨fun i j ↦ by
      rw [hz_diag]; revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨hd₀_w.le, by simp⟩, ⟨by simp, hd₁_w.le⟩⟩,
      by change Valued.v z.1.det = 1
         dsimp only [ι] at hd₀_w hd₁_w
         simp only [hz_diag, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
           Matrix.cons_val_one, map_mul, hd₀_w, hd₁_w, mul_one]⟩
    refine ⟨rfl, rfl, ⟨z, hz, hzK⟩, ?_⟩
    have hact_eq : -(z.1 0 0 * (z.1 1 1)⁻¹ * x₁) + x₂ =
        (π : New.LocField w) ^ (ε₀.val : ℤ) * ι d₀.1 *
          ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * ((ι d₀.1)⁻¹ * x₂ -
            (ι d₁.1)⁻¹ * (π : New.LocField w) ^ (-(ε₁.val : ℤ)) *
              (π : New.LocField w) ^ (ε₁.val : ℤ) * x₁)) := by
      dsimp only [ι]
      rw [hz_diag]; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_neg, zpow_natCast]
      dsimp only [ι] at hιd0 hιd1
      field_simp [π.ne_zero, hιd0, hιd1]; ring
    rw [hact_eq, map_mul, map_mul, map_zpow₀, hπv, hd₀_w, mul_one,
      ← WithZero.exp_zsmul, show (ε₀.val : ℤ) • (-1 : ℤ) = -(ε₀.val : ℤ) by simp]
    calc WithZero.exp (-(ε₀.val : ℤ)) * Valued.v _
        ≤ WithZero.exp (-(ε₀.val : ℤ)) * 1 := mul_le_mul_of_nonneg_left h01_le zero_le
      _ = WithZero.exp (-(ε₀.val : ℤ)) := mul_one _
  · rintro ⟨rfl, rfl, m, hdiff_le⟩
    obtain ⟨d₀, d₁, hm_diag, hd₀_v, hd₁_v⟩ := twSplit_Mγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m
    have hιd₀ : ι d₀.1 ≠ 0 := fun h0 ↦ d₀.ne_zero (ι.injective (by rw [h0, map_zero]))
    have hιd₁ : ι d₁.1 ≠ 0 := fun h0 ↦ d₁.ne_zero (ι.injective (by rw [h0, map_zero]))
    have hd₀_w : Valued.v (ι d₀.1) = 1 := by rw [v_locMap_ram_eq_sq w hram, hd₀_v, one_pow]
    have hd₁_w : Valued.v (ι d₁.1) = 1 := by rw [v_locMap_ram_eq_sq w hram, hd₁_v, one_pow]
    let km : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
      !![(ι d₀.1)⁻¹, (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * ((ι d₀.1)⁻¹ * x₂ - (ι d₁.1)⁻¹ * x₁);
         0, (ι d₁.1)⁻¹]
    have hkm_det : km.det = (ι d₀.1)⁻¹ * (ι d₁.1)⁻¹ := by
      dsimp only [km]; rw [Matrix.det_fin_two_of]; ring
    let k : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.mk'' km
      (by rw [hkm_det]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hιd₀) (inv_ne_zero hιd₁)))
    have hkm01_le : Valued.v (km 0 1) ≤ 1 := by
      change Valued.v ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * ((ι d₀.1)⁻¹ * x₂ - (ι d₁.1)⁻¹ * x₁)) ≤ 1
      have heq_mul : (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * ((ι d₀.1)⁻¹ * x₂ - (ι d₁.1)⁻¹ * x₁) =
          (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1)⁻¹ *
            (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂) := by
        rw [hm_diag]; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hιd₀, hιd₁]; ring
      rw [heq_mul, map_mul, map_mul, map_zpow₀, map_inv₀, hπv, hd₀_w, inv_one, mul_one,
        ← WithZero.exp_zsmul, show (-(ε₀.val : ℤ)) • (-1 : ℤ) = (ε₀.val : ℤ) by simp]
      calc WithZero.exp (ε₀.val : ℤ) * Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂)
          ≤ WithZero.exp (ε₀.val : ℤ) * WithZero.exp (-(ε₀.val : ℤ)) :=
            mul_le_mul_of_nonneg_left hdiff_le zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hk_mem : k ∈ K_w := (mem_localIntGL_iff_det w k).mpr ⟨fun i j ↦ by
      change Valued.v (km i j) ≤ 1
      revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by change Valued.v (ι d₀.1)⁻¹ ≤ 1; rw [map_inv₀, hd₀_w, inv_one], hkm01_le⟩,
        ⟨by change Valued.v (0 : New.LocField w) ≤ 1; simp,
         by change Valued.v (ι d₁.1)⁻¹ ≤ 1; rw [map_inv₀, hd₁_w, inv_one]⟩⟩,
      by change Valued.v km.det = 1
         rw [hkm_det, map_mul, map_inv₀, map_inv₀, hd₀_w, hd₁_w, inv_one, mul_one]⟩
    refine ⟨m.1, m.2.1, k, hk_mem, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    have hD : Matrix.diagonal ![ι d₀.1, ι d₁.1] = !![ι d₀.1, 0; 0, ι d₁.1] := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    have hup1 : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁).1 =
        !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x₁; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] := rfl
    have hup2 : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₂).1 =
        !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x₂; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] := rfl
    rw [Units.val_mul, Units.val_mul, hm_diag, hD, hup1, hup2]
    symm
    change (!![ι d₀.1, 0; 0, ι d₁.1] *
        !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x₁; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] * km) i j =
      !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x₂; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] i j
    revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by
        simp only [km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hιd₀]; ring,
      by
        simp only [km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast]
        field_simp [π.ne_zero, hιd₀, hιd₁]; ring⟩,
      ⟨by
        simp only [km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
      by
        simp only [km, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        field_simp [hιd₁]; ring⟩⟩

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
