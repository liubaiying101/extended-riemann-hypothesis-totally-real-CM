module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP56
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

lemma elliptic_w_glUpperBot_conj_mat {d : ℕ}
    (_hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (_hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    {Δ : New.LocField (w.below F)}
    (γ_eff : GL (Fin 2) (New.LocField w))
    {a₀ b₀ : New.LocField w}
    (hγ : γ_eff.1 = !![a₀, b₀ * New.locMap (algebraMap F (quadExtField F d)) rfl Δ; b₀, a₀])
    (ℓ : ℤ) (z : New.LocField w) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ι := New.locMap (algebraMap F (quadExtField F d)) rfl
    ((glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ_eff * σ_loc (glUpperBot w (π ^ ℓ) 1 z)).1 =
      !![(-1 : New.LocField w) ^ ℓ * (a₀ - b₀ * z),
         (π : New.LocField w) ^ (-ℓ) * (b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z));
         (-1 : New.LocField w) ^ ℓ * b₀ * (π : New.LocField w) ^ ℓ, a₀ + b₀ * σ z] ∧
    (∀ u_r w_i y_F x_F : New.LocField (w.below F),
      a₀ = b₀ * (ι u_r + ι w_i * (π : New.LocField w)) →
      z = ι y_F + ι x_F * (π : New.LocField w) →
      b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z) =
        b₀ * (ι (Δ + 2 * (ϖ : New.LocField (w.below F)) * w_i * x_F -
          y_F ^ 2 - (ϖ : New.LocField (w.below F)) * x_F ^ 2) -
          ι (2 * u_r * x_F) * (π : New.LocField w))) := by
  intro σ σ_loc ι
  have hpow_σ : σ ((π : New.LocField w) ^ ℓ) = (-1 : New.LocField w) ^ ℓ * (π : New.LocField w) ^ ℓ := by
    rw [map_zpow₀, hπσ, show -(π : New.LocField w) = (-1) * (π : New.LocField w) by ring, mul_zpow]
  have hup_inv : (glUpperBot w (π ^ ℓ) 1 z)⁻¹.1 =
      !![(π : New.LocField w) ^ (-ℓ), -z * (π : New.LocField w) ^ (-ℓ); 0, 1] := by
    simpa [Units.val_zpow_eq_zpow_val, zpow_neg] using glUpperBot_inv w (π ^ ℓ) z
  have hσ_up : (σ_loc (glUpperBot w (π ^ ℓ) 1 z)).1 =
      !![(-1 : New.LocField w) ^ ℓ * (π : New.LocField w) ^ ℓ, σ z; 0, 1] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [glUpperBot, σ_loc, Matrix.GeneralLinearGroup.map, Units.val_zpow_eq_zpow_val]
    rw [← map_zpow₀]; exact hpow_σ
  have hmat : ((glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ_eff * σ_loc (glUpperBot w (π ^ ℓ) 1 z)).1 =
      !![(-1 : New.LocField w) ^ ℓ * (a₀ - b₀ * z),
         (π : New.LocField w) ^ (-ℓ) * (b₀ * (ι Δ - z * σ z) + a₀ * (σ z - z));
         (-1 : New.LocField w) ^ ℓ * b₀ * (π : New.LocField w) ^ ℓ, a₀ + b₀ * σ z] := by
    have hπ_c : (π : New.LocField w) ^ (-ℓ) * (π : New.LocField w) ^ ℓ = 1 := by
      rw [← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero]
    rw [Units.val_mul, Units.val_mul, hup_inv, hγ, hσ_up, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    exact ⟨⟨calc _ = ((-1 : New.LocField w) ^ ℓ * (a₀ - b₀ * z)) *
                ((π : New.LocField w) ^ (-ℓ) * (π : New.LocField w) ^ ℓ) := by ring
              _ = _ := by rw [hπ_c, mul_one],
            by ring⟩,
           ⟨by ring, by ring⟩⟩
  refine ⟨hmat, fun u_r w_i y_F x_F ha hz ↦ ?_⟩
  have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField (w.below F)) := by
    rw [hϖ, hπσ]; ring
  have hσz : σ z = ι y_F - ι x_F * (π : New.LocField w) := by
    rw [hz, map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
  have hsub : σ z - z = -(2 * ι x_F * (π : New.LocField w)) := by
    rw [hσz, hz]; ring
  have hnorm : z * σ z = ι (y_F ^ 2 + (ϖ : New.LocField (w.below F)) * x_F ^ 2) := by
    rw [hσz, hz, map_add, map_mul, map_pow, map_pow]
    linear_combination -((ι x_F) ^ 2) * hπ2
  rw [ha, hnorm, hsub]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  linear_combination -(2 * b₀ * ι w_i * ι x_F) * hπ2

lemma elliptic_norm_ab_eqs {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    {t Δ : New.LocField (w.below F)} (_hΔ_ns : ¬ IsSquare Δ)
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let a₀ := γ₀.1 0 0
    let b₀ := γ₀.1 1 0
    b₀ ≠ 0 ∧ γ₀.1 = !![a₀, b₀ * ι Δ; b₀, a₀] ∧
    ∃ n_bF u_r w_i : New.LocField v,
      n_bF ≠ 0 ∧ b₀ * σ b₀ = ι n_bF ∧ u_r = n_bF⁻¹ / 2 ∧
      a₀ = b₀ * (ι u_r + ι w_i * (π : New.LocField w)) ∧
      Δ = t * n_bF⁻¹ - (n_bF⁻¹) ^ 2 / 4 - (ϖ : New.LocField v) * w_i ^ 2 ∧
      (n_bF⁻¹ / 2 - t) ^ 2 + (ϖ : New.LocField v) * w_i ^ 2 = t ^ 2 - Δ := by
  intro v ι σ a₀ b₀
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  have hγ₀_comm : γ₀ * ι_loc δ₀ = ι_loc δ₀ * γ₀ := γ_mul_incl_eq hσ w hwσ γ₀ δ₀ hnorm₀
  have hcm := congrArg Units.val hγ₀_comm
  rw [Units.val_mul, Units.val_mul, show (ι_loc δ₀).1 = !![ι t, ι Δ; 1, ι t] from by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [ι_loc, hδ₀]] at hcm
  have h00 := congrFun (congrFun hcm 0) 0
  have h10 := congrFun (congrFun hcm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00 h10
  have h11_eq : γ₀.1 1 1 = a₀ := by change γ₀.1 1 1 = γ₀.1 0 0; linear_combination h10
  have h01_eq : γ₀.1 0 1 = b₀ * ι Δ := by change γ₀.1 0 1 = γ₀.1 1 0 * ι Δ; linear_combination h00
  have hγ_mat : γ₀.1 = !![a₀, b₀ * ι Δ; b₀, a₀] := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [a₀, b₀, h01_eq, h11_eq]
  have hnm := congrArg Units.val hnorm₀
  rw [Units.val_mul, hγ_mat, show (ι_loc δ₀).1 = !![ι t, ι Δ; 1, ι t] from by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [ι_loc, hδ₀]] at hnm
  have hn00 := congrFun (congrFun hnm 0) 0
  have hn10 := congrFun (congrFun hnm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hn00 hn10
  have hσ_00 : (Matrix.GeneralLinearGroup.map σ γ₀).1 0 0 = σ a₀ := rfl
  have hσ_10 : (Matrix.GeneralLinearGroup.map σ γ₀).1 1 0 = σ b₀ := rfl
  rw [hσ_00, hσ_10] at hn00 hn10
  have heq00 : a₀ * σ a₀ + b₀ * σ b₀ * ι Δ = ι t := by linear_combination -hn00
  have heq10 : b₀ * σ a₀ + a₀ * σ b₀ = 1 := by linear_combination -hn10
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by simp [h0] at heq10
  have hσb₀_ne : σ b₀ ≠ 0 := map_zero σ ▸ σ.injective.ne hb₀_ne
  have hnb_fix : σ (b₀ * σ b₀) = b₀ * σ b₀ := by
    rw [map_mul, locMap_gal_sq hσ w hwσ]; ring
  obtain ⟨n_bF, hn_bF⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hnb_fix
  have hn_bF_ne : n_bF ≠ 0 := fun h0 ↦ mul_ne_zero hb₀_ne hσb₀_ne (by rw [← hn_bF, h0, map_zero])
  obtain ⟨⟨u_r, w_i⟩, hdec, _⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ (a₀ / b₀)
  have hσ_dec : σ (a₀ / b₀) = ι u_r - ι w_i * (π : New.LocField w) := by
    rw [hdec, map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
  have ha₀_eq : a₀ = b₀ * (ι u_r + ι w_i * (π : New.LocField w)) := by
    rw [← hdec, mul_div_cancel₀ _ hb₀_ne]
  have hu_r : u_r = n_bF⁻¹ / 2 := by
    have hsum_ur : 2 * ι u_r = ι n_bF⁻¹ := by
      have h1 : ι u_r + ι w_i * (π : New.LocField w) = a₀ / b₀ := hdec.symm
      have h2 : ι u_r - ι w_i * (π : New.LocField w) = σ a₀ / σ b₀ := by
        rw [← map_div₀]; exact hσ_dec.symm
      calc 2 * ι u_r = (ι u_r + ι w_i * (π : New.LocField w)) + (ι u_r - ι w_i * (π : New.LocField w)) := by ring
        _ = a₀ / b₀ + σ a₀ / σ b₀ := by rw [h1, h2]
        _ = (b₀ * σ a₀ + a₀ * σ b₀) / (b₀ * σ b₀) := by field_simp [hb₀_ne, hσb₀_ne]; ring
        _ = ι n_bF⁻¹ := by rw [heq10, ← hn_bF, one_div, map_inv₀]
    exact ι.injective (by rw [map_div₀, map_ofNat, ← hsum_ur]; ring)
  have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField v) := by
    rw [hϖ, hπσ]; ring
  have ha_norm : a₀ * σ a₀ = ι n_bF * ι (u_r ^ 2 + (ϖ : New.LocField v) * w_i ^ 2) := by
    have hσa₀ : σ a₀ = σ b₀ * (ι u_r - ι w_i * (π : New.LocField w)) := by
      rw [ha₀_eq, map_mul, map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
    rw [hσa₀, ha₀_eq, show b₀ * (ι u_r + ι w_i * (π : New.LocField w)) *
        (σ b₀ * (ι u_r - ι w_i * (π : New.LocField w))) =
      (b₀ * σ b₀) * ((ι u_r) ^ 2 - (ι w_i) ^ 2 * (π : New.LocField w) ^ 2) by ring,
      ← hn_bF, hπ2, map_add, map_mul, map_pow, map_pow]
    ring
  have hΔ_eq : Δ = t * n_bF⁻¹ - (n_bF⁻¹) ^ 2 / 4 - (ϖ : New.LocField v) * w_i ^ 2 := by
    have hι_eq : ι (n_bF * (u_r ^ 2 + (ϖ : New.LocField v) * w_i ^ 2) + n_bF * Δ) = ι t := by
      rw [map_add, map_mul, map_mul, ← ha_norm, hn_bF, heq00]
    have hf_eq := ι.injective hι_eq
    rw [hu_r] at hf_eq
    field_simp [hn_bF_ne] at hf_eq ⊢
    linear_combination hf_eq
  refine ⟨hb₀_ne, hγ_mat, n_bF, u_r, w_i, hn_bF_ne, hn_bF.symm, hu_r, ha₀_eq, hΔ_eq, ?_⟩
  rw [hΔ_eq]; ring

lemma elliptic_w_shifted_box_card {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ} (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    {L_min j A B : ℕ}
    (hA_lo : (L_min + 1) / 2 ≤ A) (hB_lo : L_min / 2 ≤ B)
    (hA_hi : A ≤ (L_min + j + 1) / 2) (hB_hi : B ≤ (L_min + j) / 2)
    (P_w : New.LocField w → Prop)
    (hP_cong : ∀ z₁ z₂ : New.LocField w,
      Valued.v z₁ ≤ WithZero.exp (-(L_min : ℤ)) →
      Valued.v z₂ ≤ WithZero.exp (-(L_min : ℤ)) →
      Valued.v (z₁ - z₂) ≤ WithZero.exp (-((L_min + j : ℕ) : ℤ)) →
      (P_w z₁ ↔ P_w z₂))
    (hP_iff : ∀ y_F x_F : New.LocField (w.below F),
      Valued.v y_F ≤ WithZero.exp (-(((L_min + 1) / 2 : ℕ) : ℤ)) →
      Valued.v x_F ≤ WithZero.exp (-((L_min / 2 : ℕ) : ℤ)) →
      (P_w (New.locMap (algebraMap F (quadExtField F d)) rfl y_F +
        New.locMap (algebraMap F (quadExtField F d)) rfl x_F * (π : New.LocField w)) ↔
        Valued.v y_F ≤ WithZero.exp (-(A : ℤ)) ∧ Valued.v x_F ≤ WithZero.exp (-(B : ℤ)))) :
    let v := w.below F
    let B₀_w := locIntBallSubgroup w 0
    let Bj_w := (locIntBallSubgroup w (j : ℤ)).addSubgroupOf B₀_w
    Nat.card {z' : B₀_w ⧸ Bj_w // P_w ((π : New.LocField w) ^ (L_min : ℤ) * z'.out.1)} =
      v.q ^ (L_min + j - (A + B)) := by
  intro v B₀_w Bj_w
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let Q_w (z' : New.LocField w) : Prop := P_w ((π : New.LocField w) ^ (L_min : ℤ) * z')
  have hQ_cong : ∀ z₁ z₂ : New.LocField w, Valued.v z₁ ≤ 1 → Valued.v z₂ ≤ 1 →
      Valued.v (z₁ - z₂) ≤ WithZero.exp (-(j : ℤ)) → (Q_w z₁ ↔ Q_w z₂) := by
    intro z₁ z₂ hz₁ hz₂ hd_z
    have hmul_le (z : New.LocField w) (hz : Valued.v z ≤ 1) :
        Valued.v ((π : New.LocField w) ^ (L_min : ℤ) * z) ≤ WithZero.exp (-(L_min : ℤ)) := by
      rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
        show (L_min : ℤ) • (-1 : ℤ) = -(L_min : ℤ) by simp]
      calc WithZero.exp (-(L_min : ℤ)) * Valued.v z
          ≤ WithZero.exp (-(L_min : ℤ)) * 1 := mul_le_mul_of_nonneg_left hz WithZero.exp_pos.le
        _ = WithZero.exp (-(L_min : ℤ)) := mul_one _
    refine hP_cong _ _ (hmul_le z₁ hz₁) (hmul_le z₂ hz₂) ?_
    rw [← mul_sub, map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
      show (L_min : ℤ) • (-1 : ℤ) = -(L_min : ℤ) by simp]
    calc WithZero.exp (-(L_min : ℤ)) * Valued.v (z₁ - z₂)
        ≤ WithZero.exp (-(L_min : ℤ)) * WithZero.exp (-(j : ℤ)) :=
          mul_le_mul_of_nonneg_left hd_z WithZero.exp_pos.le
      _ = WithZero.exp (-((L_min + j : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField v) := by rw [hϖ, hπσ]; ring
  rcases Nat.even_or_odd L_min with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hL_eq : L_min = 2 * s := by omega
    have hm1 : A - s ≤ (j + 1) / 2 := by omega
    have hm2 : B - s ≤ j / 2 := by omega
    have hQ_iff (a' b' : New.LocField v) (ha' : Valued.v a' ≤ 1) (hb' : Valued.v b' ≤ 1) :
        Q_w (ι a' + ι b' * (π : New.LocField w)) ↔
          Valued.v a' ≤ WithZero.exp (-((A - s : ℕ) : ℤ)) ∧
          Valued.v b' ≤ WithZero.exp (-((B - s : ℕ) : ℤ)) := by
      have hπL : (π : New.LocField w) ^ (L_min : ℤ) = ι ((-ϖ : New.LocField v) ^ s) := by
        rw [hL_eq, zpow_natCast, pow_mul, hπ2, ← map_neg, map_pow]
      have hmul_eq : (π : New.LocField w) ^ (L_min : ℤ) * (ι a' + ι b' * (π : New.LocField w)) =
          ι ((-ϖ : New.LocField v) ^ s * a') + ι ((-ϖ : New.LocField v) ^ s * b') * (π : New.LocField w) := by
        rw [hπL, map_mul, map_mul]; ring
      have hv_pow (x : New.LocField v) :
          Valued.v ((-ϖ : New.LocField v) ^ s * x) = WithZero.exp (-(s : ℤ)) * Valued.v x := by
        rw [map_mul, map_pow, Valuation.map_neg, hϖv]
        simp only [WithZero.exp]; rw [← WithZero.coe_pow]; congr 2
        exact Multiplicative.toAdd.injective (by simp)
      have hy_lo : Valued.v ((-ϖ : New.LocField v) ^ s * a') ≤
          WithZero.exp (-(((L_min + 1) / 2 : ℕ) : ℤ)) := by
        rw [hv_pow, show ((L_min + 1) / 2 : ℕ) = s by omega]
        exact (mul_le_mul_of_nonneg_left ha' WithZero.exp_pos.le).trans_eq (mul_one _)
      have hx_lo : Valued.v ((-ϖ : New.LocField v) ^ s * b') ≤
          WithZero.exp (-((L_min / 2 : ℕ) : ℤ)) := by
        rw [hv_pow, show (L_min / 2 : ℕ) = s by omega]
        exact (mul_le_mul_of_nonneg_left hb' WithZero.exp_pos.le).trans_eq (mul_one _)
      change P_w ((π : New.LocField w) ^ (L_min : ℤ) * (ι a' + ι b' * (π : New.LocField w))) ↔ _
      rw [hmul_eq, hP_iff _ _ hy_lo hx_lo, hv_pow, hv_pow]
      have hshift (x : New.LocField v) (C : ℕ) (hsC : s ≤ C) :
          WithZero.exp (-(s : ℤ)) * Valued.v x ≤ WithZero.exp (-(C : ℤ)) ↔
            Valued.v x ≤ WithZero.exp (-((C - s : ℕ) : ℤ)) := by
        constructor <;> intro h
        · have hm := mul_le_mul_of_nonneg_left h (WithZero.exp_pos (a := (s : ℤ))).le
          rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
            ← WithZero.exp_add, show (s : ℤ) + -(C : ℤ) = -((C - s : ℕ) : ℤ) by omega] at hm
        · calc WithZero.exp (-(s : ℤ)) * Valued.v x
              ≤ WithZero.exp (-(s : ℤ)) * WithZero.exp (-((C - s : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left h WithZero.exp_pos.le
            _ = WithZero.exp (-(C : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      rw [hshift a' A (by omega), hshift b' B (by omega)]
    rw [wBallQuot_box_card hd hd8 hσ w hwσ hram hπv hπσ hm1 hm2 Q_w hQ_cong hQ_iff]
    congr 1; omega
  · have hL_eq : L_min = 2 * s + 1 := by omega
    have hm1 : B - s ≤ (j + 1) / 2 := by omega
    have hm2 : A - (s + 1) ≤ j / 2 := by omega
    have hQ_iff (a' b' : New.LocField v) (ha' : Valued.v a' ≤ 1) (hb' : Valued.v b' ≤ 1) :
        Q_w (ι a' + ι b' * (π : New.LocField w)) ↔
          Valued.v a' ≤ WithZero.exp (-((B - s : ℕ) : ℤ)) ∧
          Valued.v b' ≤ WithZero.exp (-((A - (s + 1) : ℕ) : ℤ)) := by
      have hπL : (π : New.LocField w) ^ (L_min : ℤ) =
          ι ((-ϖ : New.LocField v) ^ s) * (π : New.LocField w) := by
        rw [hL_eq, zpow_natCast, pow_add, pow_one, pow_mul, hπ2, ← map_neg, map_pow]
      have hmul_eq : (π : New.LocField w) ^ (L_min : ℤ) * (ι a' + ι b' * (π : New.LocField w)) =
          ι (-ϖ * (-ϖ : New.LocField v) ^ s * b') + ι ((-ϖ : New.LocField v) ^ s * a') * (π : New.LocField w) := by
        rw [hπL]
        calc ι ((-ϖ : New.LocField v) ^ s) * (π : New.LocField w) * (ι a' + ι b' * (π : New.LocField w))
            = ι ((-ϖ : New.LocField v) ^ s) * ι b' * (π : New.LocField w) ^ 2 +
              ι ((-ϖ : New.LocField v) ^ s) * ι a' * (π : New.LocField w) := by ring
          _ = ι ((-ϖ : New.LocField v) ^ s) * ι b' * (-ι (ϖ : New.LocField v)) +
              ι ((-ϖ : New.LocField v) ^ s) * ι a' * (π : New.LocField w) := by rw [hπ2]
          _ = _ := by simp only [map_mul, map_neg]; ring
      have hv_pow (x : New.LocField v) :
          Valued.v ((-ϖ : New.LocField v) ^ s * x) = WithZero.exp (-(s : ℤ)) * Valued.v x := by
        rw [map_mul, map_pow, Valuation.map_neg, hϖv]
        simp only [WithZero.exp]; rw [← WithZero.coe_pow]; congr 2
        exact Multiplicative.toAdd.injective (by simp)
      have hv_pow1 (x : New.LocField v) :
          Valued.v (-ϖ * (-ϖ : New.LocField v) ^ s * x) = WithZero.exp (-((s + 1 : ℕ) : ℤ)) * Valued.v x := by
        rw [mul_assoc, map_mul, Valuation.map_neg, hϖv, hv_pow, ← mul_assoc, ← WithZero.exp_add]
        congr 2; omega
      have hy_lo : Valued.v (-ϖ * (-ϖ : New.LocField v) ^ s * b') ≤
          WithZero.exp (-(((L_min + 1) / 2 : ℕ) : ℤ)) := by
        rw [hv_pow1, show ((L_min + 1) / 2 : ℕ) = s + 1 by omega]
        exact (mul_le_mul_of_nonneg_left hb' WithZero.exp_pos.le).trans_eq (mul_one _)
      have hx_lo : Valued.v ((-ϖ : New.LocField v) ^ s * a') ≤
          WithZero.exp (-((L_min / 2 : ℕ) : ℤ)) := by
        rw [hv_pow, show (L_min / 2 : ℕ) = s by omega]
        exact (mul_le_mul_of_nonneg_left ha' WithZero.exp_pos.le).trans_eq (mul_one _)
      change P_w ((π : New.LocField w) ^ (L_min : ℤ) * (ι a' + ι b' * (π : New.LocField w))) ↔ _
      rw [hmul_eq, hP_iff _ _ hy_lo hx_lo, hv_pow1, hv_pow]
      have hshift (x : New.LocField v) (C k0 : ℕ) (hkC : k0 ≤ C) :
          WithZero.exp (-(k0 : ℤ)) * Valued.v x ≤ WithZero.exp (-(C : ℤ)) ↔
            Valued.v x ≤ WithZero.exp (-((C - k0 : ℕ) : ℤ)) := by
        constructor <;> intro h
        · have hm := mul_le_mul_of_nonneg_left h (WithZero.exp_pos (a := (k0 : ℤ))).le
          rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
            ← WithZero.exp_add, show (k0 : ℤ) + -(C : ℤ) = -((C - k0 : ℕ) : ℤ) by omega] at hm
        · calc WithZero.exp (-(k0 : ℤ)) * Valued.v x
              ≤ WithZero.exp (-(k0 : ℤ)) * WithZero.exp (-((C - k0 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left h WithZero.exp_pos.le
            _ = WithZero.exp (-(C : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      rw [hshift b' A (s + 1) (by omega), hshift a' B s (by omega), and_comm]
    rw [wBallQuot_box_card hd hd8 hσ w hwσ hram hπv hπσ hm1 hm2 Q_w hQ_cong hQ_iff]
    congr 1; omega

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
