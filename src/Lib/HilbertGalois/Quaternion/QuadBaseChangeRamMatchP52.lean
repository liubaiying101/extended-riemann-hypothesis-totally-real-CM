module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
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

lemma unit_val_zpow_decomp {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {π : (New.LocField u)ˣ} (hπv : Valued.v (π : New.LocField u) = WithZero.exp (-1))
    (y : (New.LocField u)ˣ) :
    ∃ (m : ℤ) (v_u : (New.LocField u)ˣ),
      Valued.v (v_u : New.LocField u) = 1 ∧ y = π ^ m * v_u := by
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr y.ne_zero)
  let m : ℤ := -Multiplicative.toAdd k
  let v_u : (New.LocField u)ˣ := π ^ (-m) * y
  refine ⟨m, v_u, ?_, by dsimp only [v_u]; group⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hπv, ← hk,
    ← WithZero.exp_zsmul, WithZero.exp, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
  exact Multiplicative.toAdd.injective (by simp [m])

lemma elliptic_w_vertex_decomp {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (g : GL (Fin 2) (New.LocField w)) :
    let v := w.below F
    let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
    let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map ι
    ∃ (ε : Fin 2) (ℓ : ℤ) (z : New.LocField w) (c : (New.LocField v)ˣ)
      (k : New.localIntGL (Fin 2) w),
      g = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
          glUpperBot w (π ^ ℓ) 1 z) * k.1 := by
  intro v ι ι_loc
  let K_w := New.localIntGL (Fin 2) w
  obtain ⟨_, ϖ, _, _, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
  have hπσ_v : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w)) =
      WithZero.exp (-1) := by
    rw [New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective, hπv]
  obtain ⟨b, k_r, hb10, hk_r, rfl⟩ := exists_upperTri_mul_K w g
  have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  obtain ⟨n₀, u₀, hu₀, hy₀⟩ := unit_val_zpow_decomp w hπv (Units.mk0 (b.1 0 0) hb00_ne)
  obtain ⟨n₁, u₁, hu₁, hy₁⟩ := unit_val_zpow_decomp w hπv (Units.mk0 (b.1 1 1) hb11_ne)
  let q₁ : ℤ := n₁ / 2
  let r₁ : ℤ := n₁ % 2
  have hqr : 2 * q₁ + r₁ = n₁ := by dsimp only [q₁, r₁]; omega
  have hr₁_bd : 0 ≤ r₁ ∧ r₁ < 2 := ⟨Int.emod_nonneg n₁ (by norm_num), Int.emod_lt_of_pos n₁ (by norm_num)⟩
  let ε : Fin 2 := ⟨r₁.toNat, by omega⟩
  have hε_eq : (ε.val : ℤ) = r₁ := by dsimp only [ε]; omega
  let c : (New.LocField v)ˣ := ϖ ^ q₁
  have hιϖ_v : Valued.v (ι (ϖ : New.LocField v)) = WithZero.exp (-2) := by
    rw [v_locMap_ram_eq_sq w hram, hϖv]
    simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp)
  have hιϖ_decomp : ∃ w_u : (New.LocField w)ˣ, Valued.v (w_u : New.LocField w) = 1 ∧
      Units.map ι.toMonoidHom ϖ = π ^ (2 : ℤ) * w_u := by
    refine ⟨π ^ (-2 : ℤ) * Units.map ι.toMonoidHom ϖ, ?_, by group⟩
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_map, map_mul, map_zpow₀, hπv]
    change WithZero.exp (-1) ^ (-2 : ℤ) * Valued.v (ι (ϖ : New.LocField v)) = 1
    rw [hιϖ_v, ← WithZero.exp_zsmul, show (-2 : ℤ) • (-1 : ℤ) = 2 by simp, ← WithZero.exp_add]
    simp
  obtain ⟨w_u, hw_u, hιϖ_eq⟩ := hιϖ_decomp
  let u₀' : (New.LocField w)ˣ := u₀ * (w_u ^ q₁)⁻¹
  let u₁' : (New.LocField w)ˣ := u₁ * (w_u ^ q₁)⁻¹
  have hu₀' : Valued.v (u₀' : New.LocField w) = 1 := by
    simp [u₀', hu₀, hw_u]
  have hu₁' : Valued.v (u₁' : New.LocField w) = 1 := by
    simp [u₁', hu₁, hw_u]
  let ℓ : ℤ := n₀ - n₁
  let k_u : GL (Fin 2) (New.LocField w) := glDiagUnit w u₀' u₁'
  have hk_u : k_u ∈ K_w := glDiagUnit_mem w hu₀' hu₁'
  let z : New.LocField w := (ι (c : New.LocField v))⁻¹ * (π : New.LocField w) ^ (-r₁) *
    b.1 0 1 * (u₁' : New.LocField w)⁻¹
  have hιc_eq : (Units.map ι.toMonoidHom c : (New.LocField w)ˣ) =
      π ^ (2 * q₁) * w_u ^ q₁ := by
    change Units.map ι.toMonoidHom (ϖ ^ q₁) = _
    rw [MonoidHom.map_zpow, hιϖ_eq, mul_zpow, ← zpow_mul]
  have h00_val : b.1 0 0 = ι (c : New.LocField v) * (π : New.LocField w) ^ r₁ *
      (π : New.LocField w) ^ ℓ * (u₀' : New.LocField w) := by
    have hb00' : b.1 0 0 = (π : New.LocField w) ^ n₀ * (u₀ : New.LocField w) := by
      simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hy₀
    have hιc' : ι (c : New.LocField v) =
        (π : New.LocField w) ^ (2 * q₁) * (w_u : New.LocField w) ^ q₁ := by
      simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hιc_eq
    rw [hb00', hιc']
    dsimp only [u₀']
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
    have hpow : (π : New.LocField w) ^ (2 * q₁) * (π : New.LocField w) ^ r₁ *
        (π : New.LocField w) ^ ℓ = (π : New.LocField w) ^ n₀ := by
      rw [← zpow_add₀ π.ne_zero, ← zpow_add₀ π.ne_zero]
      congr 1; omega
    calc (π : New.LocField w) ^ n₀ * (u₀ : New.LocField w)
        = ((π : New.LocField w) ^ (2 * q₁) * (π : New.LocField w) ^ r₁ *
            (π : New.LocField w) ^ ℓ) * (u₀ : New.LocField w) := by rw [hpow]
      _ = ((π : New.LocField w) ^ (2 * q₁) * (w_u : New.LocField w) ^ q₁) *
            (π : New.LocField w) ^ r₁ * (π : New.LocField w) ^ ℓ *
            ((u₀ : New.LocField w) * ((w_u : New.LocField w) ^ q₁)⁻¹) := by
            field_simp [(w_u ^ q₁).ne_zero]
  have h11_val : b.1 1 1 = ι (c : New.LocField v) * (π : New.LocField w) ^ r₁ *
      (u₁' : New.LocField w) := by
    have hb11' : b.1 1 1 = (π : New.LocField w) ^ n₁ * (u₁ : New.LocField w) := by
      simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hy₁
    have hιc' : ι (c : New.LocField v) =
        (π : New.LocField w) ^ (2 * q₁) * (w_u : New.LocField w) ^ q₁ := by
      simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hιc_eq
    rw [hb11', hιc']
    dsimp only [u₁']
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
    have hpow : (π : New.LocField w) ^ (2 * q₁) * (π : New.LocField w) ^ r₁ =
        (π : New.LocField w) ^ n₁ := by
      rw [← zpow_add₀ π.ne_zero, hqr]
    calc (π : New.LocField w) ^ n₁ * (u₁ : New.LocField w)
        = ((π : New.LocField w) ^ (2 * q₁) * (π : New.LocField w) ^ r₁) *
            (u₁ : New.LocField w) := by rw [hpow]
      _ = ((π : New.LocField w) ^ (2 * q₁) * (w_u : New.LocField w) ^ q₁) *
            (π : New.LocField w) ^ r₁ *
            ((u₁ : New.LocField w) * ((w_u : New.LocField w) ^ q₁)⁻¹) := by
            field_simp [(w_u ^ q₁).ne_zero]
  have hb_eq : b = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
        glUpperBot w (π ^ ℓ) 1 z) * k_u := by
    apply Units.ext
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    have hsc1 : (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).1 =
        !![ι (c : New.LocField v), 0; 0, ι (c : New.LocField v)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ι_loc]
    have hsc2 : (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ))).1 =
        !![(π : New.LocField w) ^ r₁, 0; 0, (π : New.LocField w) ^ r₁] := by
      rw [scalar_gl_val, hε_eq, Units.val_zpow_eq_zpow_val]
    have hup : (glUpperBot w (π ^ ℓ) 1 z).1 = !![(π : New.LocField w) ^ ℓ, z; 0, 1] := by
      simp [glUpperBot, Units.val_zpow_eq_zpow_val]
    have hku : k_u.1 = !![(u₀' : New.LocField w), 0; 0, (u₁' : New.LocField w)] := rfl
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hsc1, hsc2, hup, hku]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      rw [h00_val]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add]
      dsimp only [z]
      have hιc_ne : ι (c : New.LocField v) ≠ 0 := fun h0 ↦ c.ne_zero (ι.injective (by simp at h0))
      calc b.1 0 1 = b.1 0 1 * (ι (c : New.LocField v) * (ι (c : New.LocField v))⁻¹) *
            ((π : New.LocField w) ^ r₁ * (π : New.LocField w) ^ (-r₁)) *
            ((u₁' : New.LocField w)⁻¹ * (u₁' : New.LocField w)) := by
              rw [mul_inv_cancel₀ hιc_ne, mul_one, ← zpow_add₀ π.ne_zero, add_neg_cancel, zpow_zero,
                mul_one, inv_mul_cancel₀ u₁'.ne_zero, mul_one]
        _ = _ := by ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      rw [h11_val]; ring
  refine ⟨ε, ℓ, z, c, ⟨k_u * k_r, K_w.mul_mem hk_u hk_r⟩, ?_⟩
  change b * k_r = _ * (_ * _) * (k_u * k_r)
  rw [hb_eq]; group

lemma elliptic_w_vertex_unique {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (ε₁ ε₂ : Fin 2) (ℓ₁ ℓ₂ : ℤ) (z₁ z₂ : New.LocField w)
    (c : (New.LocField (w.below F))ˣ) (k : GL (Fin 2) (New.LocField w))
    (hk : k ∈ New.localIntGL (Fin 2) w)
    (heq : Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₁.val : ℤ)) *
        glUpperBot w (π ^ ℓ₁) 1 z₁ =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₂.val : ℤ)) *
          glUpperBot w (π ^ ℓ₂) 1 z₂) * k) :
    Valued.v (c : New.LocField (w.below F)) = 1 ∧ ε₁ = ε₂ ∧ ℓ₁ = ℓ₂ ∧
      Valued.v (z₁ - z₂) ≤ WithZero.exp (-ℓ₁) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let S₁ := Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₁.val : ℤ))
  let S₂ := Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₂.val : ℤ))
  let Sc := ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)
  have hk_eq : k = (glUpperBot w (π ^ ℓ₂) 1 z₂)⁻¹ * S₂⁻¹ * Sc⁻¹ * S₁ *
      glUpperBot w (π ^ ℓ₁) 1 z₁ := by
    calc k = (glUpperBot w (π ^ ℓ₂) 1 z₂)⁻¹ * S₂⁻¹ * Sc⁻¹ *
          (Sc * (S₂ * glUpperBot w (π ^ ℓ₂) 1 z₂) * k) := by group
      _ = _ := by dsimp only [S₁, S₂, Sc]; rw [← heq]; group
  have hb2_inv : (glUpperBot w (π ^ ℓ₂) 1 z₂)⁻¹.1 =
      !![(π : New.LocField w) ^ (-ℓ₂), -z₂ * (π : New.LocField w) ^ (-ℓ₂); 0, 1] := by
    simpa [Units.val_zpow_eq_zpow_val, zpow_neg] using glUpperBot_inv w (π ^ ℓ₂) z₂
  have hS₁ : S₁.1 = !![(π : New.LocField w) ^ (ε₁.val : ℤ), 0; 0, (π : New.LocField w) ^ (ε₁.val : ℤ)] := by
    rw [scalar_gl_val, Units.val_zpow_eq_zpow_val]
  have hS₂_inv : S₂⁻¹.1 =
      !![(π : New.LocField w) ^ (-(ε₂.val : ℤ)), 0; 0, (π : New.LocField w) ^ (-(ε₂.val : ℤ))] := by
    have hS₂ : S₂⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (-(ε₂.val : ℤ))) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
    rw [hS₂, scalar_gl_val, Units.val_zpow_eq_zpow_val]
  have hSc_inv : Sc⁻¹.1 = !![(ι (c : New.LocField v))⁻¹, 0; 0, (ι (c : New.LocField v))⁻¹] := by
    have hSc : Sc⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom c⁻¹) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Sc, ι_loc, map_inv]
    rw [hSc, scalar_gl_val]; simp [Units.coe_map]
  have hup1 : (glUpperBot w (π ^ ℓ₁) 1 z₁).1 = !![(π : New.LocField w) ^ ℓ₁, z₁; 0, 1] := by
    simp [glUpperBot, Units.val_zpow_eq_zpow_val]
  have hk_mat : k.1 = !![(ι (c : New.LocField v))⁻¹ *
        (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) + ℓ₁ - ℓ₂),
      (ι (c : New.LocField v))⁻¹ *
        (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) - ℓ₂) * (z₁ - z₂);
      0, (ι (c : New.LocField v))⁻¹ *
        (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ))] := by
    rw [hk_eq, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      hb2_inv, hS₂_inv, hSc_inv, hS₁, hup1]
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨(by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          have hιc_ne : ι (c : New.LocField v) ≠ 0 :=
            fun h0 ↦ c.ne_zero (ι.injective (by simp at h0))
          rw [show (ε₁.val : ℤ) - (ε₂.val : ℤ) + ℓ₁ - ℓ₂ =
              (-ℓ₂) + (-(ε₂.val : ℤ)) + (ε₁.val : ℤ) + ℓ₁ by omega,
            zpow_add₀ π.ne_zero, zpow_add₀ π.ne_zero, zpow_add₀ π.ne_zero]
          ring),
        (by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          rw [show (ε₁.val : ℤ) - (ε₂.val : ℤ) - ℓ₂ =
              (-ℓ₂) + (-(ε₂.val : ℤ)) + (ε₁.val : ℤ) by omega,
            zpow_add₀ π.ne_zero, zpow_add₀ π.ne_zero]
          ring)⟩,
      ⟨(by simp [Matrix.mul_apply, Fin.sum_univ_two]),
        (by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          rw [sub_eq_add_neg, add_comm (ε₁.val : ℤ), zpow_add₀ π.ne_zero]; ring)⟩⟩
  have hk_int := (mem_localIntGL_iff_det w k).mp hk
  have h00 := hk_int.1 0 0
  have h11 := hk_int.1 1 1
  have h01 := hk_int.1 0 1
  have hdet : Valued.v k.1.det = 1 := hk_int.2
  rw [hk_mat] at h00 h11 h01 hdet
  change Valued.v ((ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) + ℓ₁ - ℓ₂)) ≤ 1 at h00
  change Valued.v ((ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ))) ≤ 1 at h11
  change Valued.v ((ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) - ℓ₂) * (z₁ - z₂)) ≤ 1 at h01
  change Valued.v (!![(ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) + ℓ₁ - ℓ₂),
    (ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) - ℓ₂) * (z₁ - z₂);
    0, (ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ))] : Matrix _ _ (New.LocField w)).det = 1 at hdet
  rw [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet
  have h00_eq : Valued.v ((ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ) + ℓ₁ - ℓ₂)) = 1 :=
    le_antisymm h00 (by
      by_contra! hlt
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11 zero_le zero_lt_one).ne hdet)
  have h11_eq : Valued.v ((ι (c : New.LocField v))⁻¹ *
      (π : New.LocField w) ^ ((ε₁.val : ℤ) - (ε₂.val : ℤ))) = 1 :=
    le_antisymm h11 (by
      by_contra! hlt
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h00 hlt zero_le zero_lt_one).ne hdet)
  obtain ⟨kc, hkc⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr c.ne_zero)
  have hιc_v : Valued.v (ι (c : New.LocField v)) = WithZero.exp (2 * Multiplicative.toAdd kc) := by
    rw [v_locMap_ram_eq_sq w hram, ← hkc, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp)
  have h11_exp : -(2 * Multiplicative.toAdd kc) + ((ε₂.val : ℤ) - (ε₁.val : ℤ)) = 0 := by
    rw [map_mul, map_inv₀, hιc_v, map_zpow₀, hπv, ← WithZero.exp_neg, ← WithZero.exp_zsmul,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at h11_eq
    simpa using h11_eq
  have hε_eq : ε₁ = ε₂ := Fin.ext (by omega)
  have hc_v : Valued.v (c : New.LocField v) = 1 := by
    rw [← hkc, ← WithZero.coe_one, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    have hε_val : (ε₁.val : ℤ) = (ε₂.val : ℤ) := congrArg (fun x : Fin 2 ↦ (x.val : ℤ)) hε_eq
    rw [hε_val, sub_self, zero_add] at h00_eq
    rw [map_mul, map_inv₀, v_locMap_ram_eq_sq w hram, hc_v, one_pow, inv_one, one_mul,
      map_zpow₀, hπv, ← WithZero.exp_zsmul, ← WithZero.exp_zero, WithZero.exp_inj] at h00_eq
    have h00_neg : -(ℓ₁ - ℓ₂) = 0 := by simpa using h00_eq
    omega
  refine ⟨hc_v, hε_eq, hℓ_eq, ?_⟩
  rw [hε_eq, sub_self, zero_sub, map_mul, map_mul, map_inv₀, v_locMap_ram_eq_sq w hram,
    hc_v, one_pow, inv_one, one_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
    show (-ℓ₂) • (-1 : ℤ) = ℓ₂ by simp] at h01
  have hz := mul_le_mul_of_nonneg_left h01 (WithZero.exp_pos (a := -ℓ₂)).le
  rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul, mul_one] at hz
  exact hℓ_eq ▸ hz

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
