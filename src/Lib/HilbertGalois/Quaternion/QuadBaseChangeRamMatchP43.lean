module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP39
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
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

lemma twSplit_stab_raw {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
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
    (ε₀ ε₁ : Fin 2) (x : New.LocField w) (z : GL (Fin 2) (New.LocField w)) :
    z ∈ twistedCentralizer w hwσ γ ⊓
        (New.localIntGL (Fin 2) w).map (MulAut.conj (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)).toMonoidHom ↔
      ∃ m : ↥(twistedCentralizer w hwσ γ ⊓ New.localIntGL (Fin 2) w), m.1 = z ∧
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x) ≤ WithZero.exp (-(ε₀.val : ℤ)) := by
  let K_w := New.localIntGL (Fin 2) w
  let Z_γ := twistedCentralizer w hwσ γ
  change z ∈ Z_γ ⊓ K_w.map (MulAut.conj (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)).toMonoidHom ↔
      ∃ m : ↥(Z_γ ⊓ K_w), m.1 = z ∧
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x) ≤ WithZero.exp (-(ε₀.val : ℤ))
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hzZ, k, hkK, hzk⟩
    have hzk' : k = (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * z *
        glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x := by
      calc k = (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ *
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x) * k *
              (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹) *
            (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x) := by group
        _ = _ := by rw [hzk]
    obtain ⟨d₀, d₁, hz_diag⟩ := twSplit_Zγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm z hzZ
    have hb_inv : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹.1 =
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹] := by
      let B : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹]
      have hmul : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val]
             field_simp [π.ne_zero]; ring⟩,
          ⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero]⟩⟩
      calc ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 =
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 *
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B) := by rw [hmul]
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ *
            glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = B := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hk_eq : k.1 = !![ι d₀.1, (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1 - ι d₁.1) * x;
        0, ι d₁.1] := by
      have hD : Matrix.diagonal ![ι d₀.1, ι d₁.1] = !![ι d₀.1, 0; 0, ι d₁.1] := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      have hup : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 =
          !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] := rfl
      rw [hzk', Units.val_mul, Units.val_mul, hb_inv, hz_diag, hD, hup]
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          field_simp [(π ^ ε₀.val).ne_zero]; ring,
        by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
            Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast]
          field_simp [π.ne_zero]; ring⟩,
        ⟨by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
        by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          field_simp [(π ^ ε₁.val).ne_zero]; ring⟩⟩
    have hk_int := (mem_localIntGL_iff_det w k).mp hkK
    have h00_le := hk_int.1 0 0
    have h11_le := hk_int.1 1 1
    have h01_le := hk_int.1 0 1
    have hdet_k : Valued.v k.1.det = 1 := hk_int.2
    rw [hk_eq] at h00_le h11_le h01_le hdet_k
    change Valued.v (ι d₀.1) ≤ 1 at h00_le
    change Valued.v (ι d₁.1) ≤ 1 at h11_le
    change Valued.v ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1 - ι d₁.1) * x) ≤ 1 at h01_le
    change Valued.v (!![ι d₀.1, _; 0, ι d₁.1] : Matrix _ _ (New.LocField w)).det = 1 at hdet_k
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet_k
    have hd₀_w : Valued.v (ι d₀.1) = 1 := le_antisymm h00_le (by
      by_contra! hlt
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11_le zero_le zero_lt_one).ne hdet_k)
    have hd₁_w : Valued.v (ι d₁.1) = 1 := le_antisymm h11_le (by
      by_contra! hlt
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h00_le hlt zero_le zero_lt_one).ne hdet_k)
    have hzK : z ∈ K_w := (mem_localIntGL_iff_det w z).mpr ⟨fun i j ↦ by
      rw [hz_diag]; revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨hd₀_w.le, by simp⟩, ⟨by simp, hd₁_w.le⟩⟩,
      by change Valued.v z.1.det = 1
         dsimp only [ι] at hd₀_w hd₁_w
         simp only [hz_diag, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
           Matrix.cons_val_one, map_mul, hd₀_w, hd₁_w, mul_one]⟩
    refine ⟨⟨z, hzZ, hzK⟩, rfl, ?_⟩
    have hιd₁ : ι d₁.1 ≠ 0 := fun h0 ↦ d₁.ne_zero (ι.injective (by rw [h0, map_zero]))
    have heq_mul : -(z.1 0 0 * (z.1 1 1)⁻¹ * x) + x =
        -((π : New.LocField w) ^ (ε₀.val : ℤ) * (ι d₁.1)⁻¹ *
          ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1 - ι d₁.1) * x)) := by
      dsimp only [ι]
      rw [hz_diag]; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        zpow_neg, zpow_natCast]
      dsimp only [ι] at hιd₁
      field_simp [π.ne_zero, hιd₁]; ring
    rw [heq_mul, Valuation.map_neg, map_mul, map_mul, map_zpow₀, map_inv₀, hπv, hd₁_w, inv_one,
      mul_one, ← WithZero.exp_zsmul, show (ε₀.val : ℤ) • (-1 : ℤ) = -(ε₀.val : ℤ) by simp]
    calc WithZero.exp (-(ε₀.val : ℤ)) * Valued.v _
        ≤ WithZero.exp (-(ε₀.val : ℤ)) * 1 := mul_le_mul_of_nonneg_left h01_le zero_le
      _ = WithZero.exp (-(ε₀.val : ℤ)) := mul_one _
  · rintro ⟨m, rfl, hdiff_le⟩
    obtain ⟨d₀, d₁, hm_diag, hd₀_v, hd₁_v⟩ := twSplit_Mγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m
    have hd₀_w : Valued.v (ι d₀.1) = 1 := by rw [v_locMap_ram_eq_sq w hram, hd₀_v, one_pow]
    have hd₁_w : Valued.v (ι d₁.1) = 1 := by rw [v_locMap_ram_eq_sq w hram, hd₁_v, one_pow]
    have hb_inv : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹.1 =
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹] := by
      let B : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹]
      have hmul : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val]
             field_simp [π.ne_zero]; ring⟩,
          ⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero]⟩⟩
      calc ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 =
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 *
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B) := by rw [hmul]
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ *
            glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = B := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    let k := (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * m.1 *
      glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x
    have hk_eq : k.1 = !![ι d₀.1, (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1 - ι d₁.1) * x;
        0, ι d₁.1] := by
      have hD : Matrix.diagonal ![ι d₀.1, ι d₁.1] = !![ι d₀.1, 0; 0, ι d₁.1] := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      have hup : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 =
          !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] := rfl
      dsimp only [k]; rw [Units.val_mul, Units.val_mul, hb_inv, hm_diag, hD, hup]
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          field_simp [(π ^ ε₀.val).ne_zero]; ring,
        by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
            Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast]
          field_simp [π.ne_zero]; ring⟩,
        ⟨by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
        by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          field_simp [(π ^ ε₁.val).ne_zero]; ring⟩⟩
    have h01_le : Valued.v ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1 - ι d₁.1) * x) ≤ 1 := by
      have hιd₁ : ι d₁.1 ≠ 0 := fun h0 ↦ d₁.ne_zero (ι.injective (by rw [h0, map_zero]))
      have heq_mul : (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * (ι d₀.1 - ι d₁.1) * x =
          -((π : New.LocField w) ^ (-(ε₀.val : ℤ)) * ι d₁.1 * (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x)) := by
        dsimp only [ι]
        rw [hm_diag]; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [ι] at hιd₁
        field_simp [π.ne_zero, hιd₁]; ring
      rw [heq_mul, Valuation.map_neg, map_mul, map_mul, map_zpow₀, hπv, hd₁_w, mul_one,
        ← WithZero.exp_zsmul, show (-(ε₀.val : ℤ)) • (-1 : ℤ) = (ε₀.val : ℤ) by simp]
      calc WithZero.exp (ε₀.val : ℤ) * Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x) + x)
          ≤ WithZero.exp (ε₀.val : ℤ) * WithZero.exp (-(ε₀.val : ℤ)) :=
            mul_le_mul_of_nonneg_left hdiff_le zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hkK : k ∈ K_w := (mem_localIntGL_iff_det w k).mpr ⟨fun i j ↦ by
      revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; rw [hk_eq]
      exact ⟨⟨hd₀_w.le, h01_le⟩, ⟨by simp, hd₁_w.le⟩⟩,
      by change Valued.v k.1.det = 1
         rw [hk_eq, Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul, hd₀_w, hd₁_w, mul_one]⟩
    exact ⟨m.2.1, k, hkK, by dsimp only [k]; group⟩

lemma twSplit_conj_ball_iff {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) {μ₁ μ₂ : New.LocField w}
    (hγ : γ.1 = Matrix.diagonal ![μ₁, μ₂])
    (hμ₁_v : Valued.v μ₁ ≤ 1) (hμ₂_v : Valued.v μ₂ ≤ 1)
    (hdet_w : Valued.v (γ.det : New.LocField w) = WithZero.exp (-(k : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (ε₀ ε₁ : Fin 2) (x : New.LocField w) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    matBallFn w k ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * γ *
      σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)) =
    if Valued.v (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x) ≤ WithZero.exp (-(ε₀.val : ℤ))
    then 1 else 0 := by
  intro σ_loc
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have htw_conj :
      ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * γ *
        σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)).1 =
      !![((-1 : ℤ) ^ ε₀.val : New.LocField w) * μ₁,
         (π : New.LocField w) ^ (-(ε₀.val : ℤ)) * twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x;
         0,
         ((-1 : ℤ) ^ ε₁.val : New.LocField w) * μ₂] := by
    have hb_inv : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹.1 =
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹] := by
      let B : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
        !![((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹,
          -x * ((π ^ ε₀.val : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
            ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹;
          0, ((π ^ ε₁.val : (New.LocField w)ˣ) : New.LocField w)⁻¹]
      have hmul : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B = 1 := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
        exact ⟨⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val]
             field_simp [π.ne_zero]; ring⟩,
          ⟨by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [B, glUpperBot, Matrix.mul_apply, Fin.sum_univ_two,
            Units.val_pow_eq_pow_val, π.ne_zero]⟩⟩
      calc ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 =
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹).1 *
            ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B) := by rw [hmul]
        _ = ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ *
            glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 * B := by
            rw [← Matrix.mul_assoc, Units.val_mul]
        _ = B := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hD : Matrix.diagonal ![μ₁, μ₂] = !![μ₁, 0; 0, μ₂] := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    have hσ_mat : (σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)).1 =
        !![((-1 : New.LocField w) ^ ε₀.val) * (π : New.LocField w) ^ ε₀.val, σ x;
           0, ((-1 : New.LocField w) ^ ε₁.val) * (π : New.LocField w) ^ ε₁.val] := by
      rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      have hσ_pow (e : Fin 2) :
          σ ((π ^ e.val : (New.LocField w)ˣ).1) =
            ((-1 : New.LocField w) ^ e.val) * (π : New.LocField w) ^ e.val := by
        rw [Units.val_pow_eq_pow_val, map_pow, show σ (π : New.LocField w) = -(π : New.LocField w) from hπσ,
          neg_pow]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change σ ((π ^ ε₀.val : (New.LocField w)ˣ).1) = _; exact hσ_pow ε₀
      · rfl
      · change σ 0 = 0; exact map_zero σ
      · change σ ((π ^ ε₁.val : (New.LocField w)ˣ).1) = _; exact hσ_pow ε₁
    rw [Units.val_mul, Units.val_mul, hb_inv, hγ, hD, hσ_mat]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Units.val_pow_eq_pow_val,
          Int.cast_neg, Int.cast_one]
        field_simp [π.ne_zero]; ring,
      by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          Units.val_pow_eq_pow_val, twSplitL, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          zpow_neg, zpow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
        field_simp [π.ne_zero]; ring⟩,
      ⟨by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
      by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Units.val_pow_eq_pow_val,
          Int.cast_neg, Int.cast_one]
        field_simp [π.ne_zero]; ring⟩⟩
  let g := (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * γ *
    σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)
  have hg_det : Valued.v (g.det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
    have hg_eq : g.1.det = ((-1 : ℤ) ^ ε₀.val : New.LocField w) *
        ((-1 : ℤ) ^ ε₁.val : New.LocField w) * (γ.det : New.LocField w) := by
      rw [htw_conj, Matrix.det_fin_two_of, mul_zero, sub_zero]
      change _ = _ * _ * γ.1.det
      rw [hγ, Matrix.det_diagonal, Fin.prod_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hsg (e : Fin 2) : Valued.v (((-1 : ℤ) ^ e.val : New.LocField w)) = 1 := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp
    change Valued.v g.1.det = _
    rw [hg_eq, map_mul, map_mul, hsg ε₀, hsg ε₁, one_mul, one_mul, hdet_w]
  dsimp only [matBallFn]
  have hcond_iff : ((∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
      Valued.v (g.det : New.LocField w) = WithZero.exp (-(k : ℤ))) ↔
      Valued.v (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x) ≤ WithZero.exp (-(ε₀.val : ℤ)) := by
    rw [and_iff_left hg_det, htw_conj]
    have hsg (e : Fin 2) : Valued.v (((-1 : ℤ) ^ e.val : New.LocField w)) = 1 := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp
    constructor
    · intro h
      have h01 := h 0 1
      change Valued.v ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) *
        twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x) ≤ 1 at h01
      rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show (-(ε₀.val : ℤ)) • (-1 : ℤ) = (ε₀.val : ℤ) by simp] at h01
      calc Valued.v (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x)
          = WithZero.exp (-(ε₀.val : ℤ)) * (WithZero.exp (ε₀.val : ℤ) * Valued.v _) := by
            rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ ≤ WithZero.exp (-(ε₀.val : ℤ)) * 1 := mul_le_mul_of_nonneg_left h01 zero_le
        _ = WithZero.exp (-(ε₀.val : ℤ)) := mul_one _
    · intro hx i j
      revert i j; rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      refine ⟨⟨by simp [hμ₁_v], ?_⟩, ⟨by simp, by simp [hμ₂_v]⟩⟩
      change Valued.v ((π : New.LocField w) ^ (-(ε₀.val : ℤ)) *
        twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x) ≤ 1
      rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show (-(ε₀.val : ℤ)) • (-1 : ℤ) = (ε₀.val : ℤ) by simp]
      calc WithZero.exp (ε₀.val : ℤ) * Valued.v (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x)
          ≤ WithZero.exp (ε₀.val : ℤ) * WithZero.exp (-(ε₀.val : ℤ)) :=
            mul_le_mul_of_nonneg_left hx zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
  by_cases hc : Valued.v (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val) x) ≤ WithZero.exp (-(ε₀.val : ℤ))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond_iff.mpr hc) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond_iff.mp h) hc,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
