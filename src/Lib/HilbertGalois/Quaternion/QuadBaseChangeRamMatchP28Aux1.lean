module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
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

section CentralizerAndFiniteness
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_twistedDC_σ_Kw {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (k : GL (Fin 2) (New.LocField w)) (hk : k ∈ New.localIntGL (Fin 2) w) :
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) k ∈
      New.localIntGL (Fin 2) w := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  rw [mem_localIntGL_iff_det w] at hk ⊢
  refine ⟨fun i j ↦ ?_, ?_⟩
  · change Valued.v (σ (k.1 i j)) ≤ 1; rw [hσv]; exact hk.1 i j
  · change Valued.v (Matrix.GeneralLinearGroup.map σ k).1.det = 1
    have hdet : (Matrix.GeneralLinearGroup.map σ k).1.det = σ k.1.det := by
      simp [Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
    rw [hdet, hσv]; exact hk.2

lemma finite_twistedDC_mem_Zγ {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (g : GL (Fin 2) (New.LocField w))
    (hσg : Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) g = g)
    (hcomm : g * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ * g) :
    g ∈ twistedCentralizer w hwσ γ := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  change g * γ * (Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) g)⁻¹ = γ
  have hreg_w : ((ι_loc δ : Matrix (Fin 2) (Fin 2) (New.LocField w))).trace ^ 2 ≠
      4 * ((ι_loc δ).det : New.LocField w) := by
    have htr : ((ι_loc δ : Matrix (Fin 2) (Fin 2) (New.LocField w))).trace = ι δ.1.trace := by
      simp [ι_loc, Matrix.trace_fin_two, map_add]
    have hdet : ((ι_loc δ).det : New.LocField w) = ι (δ.det : New.LocField v) := by
      simp [ι_loc, Matrix.det_fin_two, map_sub, map_mul]
    rw [htr, hdet, ← map_pow, ← map_ofNat ι 4, ← map_mul]
    exact fun h0 ↦ hreg (ι.injective h0)
  have hγ_comm := γ_mul_incl_eq hσ w hwσ γ δ hnorm
  have hgγ : g * γ = γ * g := Units.ext (mat_comm_comm hreg_w
    (congrArg Units.val hcomm) (congrArg Units.val hγ_comm))
  rw [hσg, hgγ]; group

lemma finite_twistedDC_val_even_odd_decomp {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (π : (New.LocField w)ˣ)
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (y : (New.LocField w)ˣ) :
    let v := w.below F
    let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
    let ϖ_v := New.uniformizer v
    ∃ (k : ℤ) (ε : ℕ) (u : (New.LocField w)ˣ), (ε = 0 ∨ ε = 1) ∧
      Valued.v (u : New.LocField w) = 1 ∧
      y = Units.map ι.toMonoidHom (ϖ_v ^ k) * π ^ ε * u := by
  intro v ι ϖ_v
  have hιϖv : Valued.v (ι (ϖ_v : New.LocField v)) = WithZero.exp (-2) := by
    rw [v_locMap_ram_eq_sq w hram, New.v_uniformizer v, ← WithZero.exp_nsmul]; simp
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr y.ne_zero)
  let neg_m : ℤ := -Multiplicative.toAdd m
  let k : ℤ := neg_m / 2
  let ε_int : ℤ := neg_m % 2
  have hε_nonneg : 0 ≤ ε_int := Int.emod_nonneg neg_m two_ne_zero
  have hε_lt : ε_int < 2 := Int.emod_lt_of_pos neg_m two_pos
  let ε : ℕ := ε_int.toNat
  have hε_eq : (ε : ℤ) = ε_int := Int.toNat_of_nonneg hε_nonneg
  have hε_cases : ε = 0 ∨ ε = 1 := by omega
  let z : (New.LocField w)ˣ := Units.map ι.toMonoidHom (ϖ_v ^ k) * π ^ ε
  let u : (New.LocField w)ˣ := z⁻¹ * y
  refine ⟨k, ε, u, hε_cases, ?_, by dsimp only [u, z]; group⟩
  have hz_v : Valued.v (z : New.LocField w) = WithZero.exp (-neg_m) := by
    rw [Units.val_mul, Units.coe_map]
    change Valued.v (ι ((ϖ_v ^ k : (New.LocField v)ˣ) : New.LocField v) *
        ((π ^ ε : (New.LocField w)ˣ) : New.LocField w)) = _
    rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_mul, map_pow, map_zpow₀,
      map_zpow₀, hιϖv, hπv, ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    have hdiv : 2 * k + (ε : ℤ) = neg_m := by rw [hε_eq]; dsimp only [k, ε_int]; omega
    simp only [zsmul_eq_mul, nsmul_eq_mul]; linear_combination -hdiv
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hz_v, ← hm, WithZero.exp,
    ← WithZero.coe_inv, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  simp [neg_m]

lemma finite_twistedDC_ell_split_setup {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (π : (New.LocField w)ˣ)
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (P : GL (Fin 2) (New.LocField (w.below F)))
    {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ)
    (hδ₀_eq : (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
      (P⁻¹ * δ * P)).1 = !![New.locMap (algebraMap F (quadExtField F d)) rfl t,
        New.locMap (algebraMap F (quadExtField F d)) rfl Δ; 1,
        New.locMap (algebraMap F (quadExtField F d)) rfl t])
    (hιΔ_sq : IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
    let v := w.below F
    let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
    let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let ι_loc := Matrix.GeneralLinearGroup.map ι
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let δ₀ := P⁻¹ * δ * P
    let γ₀ := (ι_loc P)⁻¹ * γ * (ι_loc P)
    let w₀ : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by rw [Matrix.det_fin_two_of]; norm_num)
    ∃ (Pw : GL (Fin 2) (New.LocField w)) (ν₁ ν₂ : (New.LocField w)ˣ)
      (k_low k_ν₂ : Multiplicative ℤ),
      σ_loc Pw = Pw * w₀ ∧
      (Pw⁻¹ * γ₀ * Pw).1 = Matrix.diagonal ![ν₁.1, ν₂.1] ∧
      (∀ d₁ d₂ : (New.LocField w)ˣ,
        glDiagUnit w d₁ d₂ * (Pw⁻¹ * ι_loc δ₀ * Pw) =
          (Pw⁻¹ * ι_loc δ₀ * Pw) * glDiagUnit w d₁ d₂) ∧
      Valued.v (ν₂ : New.LocField w) = k_ν₂ ∧
      ∀ c : New.LocField w,
        (k_low : WithZero (Multiplicative ℤ)) ≤
          Valued.v ((ν₁ : New.LocField w) - (ν₂ : New.LocField w) * (c * σ c)) := by
  intro v ι σ ι_loc σ_loc δ₀ γ₀ w₀
  let P_w := ι_loc P
  have h2w : Valued.v (2 : New.LocField w) = 1 := v_two_eq_one_w hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hnorm₀ : ι_loc δ₀ = γ₀ * σ_loc γ₀ := by
    have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
    calc ι_loc δ₀ = P_w⁻¹ * ι_loc δ * P_w := by simp [δ₀, P_w, ι_loc, map_mul, map_inv]
      _ = P_w⁻¹ * (γ * σ_loc γ) * P_w := by rw [hnorm]
      _ = (P_w⁻¹ * γ * P_w) * (P_w⁻¹ * σ_loc γ * P_w) := by group
      _ = γ₀ * ((σ_loc P_w)⁻¹ * σ_loc γ * σ_loc P_w) := by rw [hσP]
      _ = γ₀ * σ_loc γ₀ := by rw [← map_inv, ← map_mul, ← map_mul]
  obtain ⟨π₀, hπ₀_sq⟩ := hιΔ_sq
  rw [← sq] at hπ₀_sq
  have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ hΔ_ne (ι.injective (by rw [hπ₀_sq, h0, zero_pow two_ne_zero, map_zero]))
  have hπ₀_σ : σ π₀ = -π₀ := by
    have hsq_eq : (σ π₀) ^ 2 = π₀ ^ 2 := by
      rw [← map_pow, ← hπ₀_sq, locMap_gal_comp_incl w hwσ Δ, hπ₀_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hfix | hneg
    · obtain ⟨r₀, hr₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hfix
      exfalso; apply hΔ_ns
      refine ⟨r₀, ι.injective ?_⟩
      rw [map_mul, hr₀, ← sq, hπ₀_sq]
    · exact hneg
  let Pw_m : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![π₀, -π₀; 1, 1]
  have hPw_det : Pw_m.det = 2 * π₀ := by dsimp only [Pw_m]; rw [Matrix.det_fin_two_of]; ring
  have h2_ne_w : (2 : New.LocField w) ≠ 0 := fun h0 ↦ by
    rw [h0, Valuation.map_zero] at h2w; exact zero_ne_one h2w
  let Pw : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' Pw_m (isUnit_iff_ne_zero.mpr (hPw_det ▸ mul_ne_zero h2_ne_w hπ₀_ne))
  have hσPw : σ_loc Pw = Pw * w₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change σ (Pw_m i j) = (Pw_m * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (New.LocField w))) i j
    fin_cases i <;> fin_cases j <;> simp [Pw_m, Matrix.mul_apply, Fin.sum_univ_two, hπ₀_σ]
  let γ₁ : GL (Fin 2) (New.LocField w) := Pw⁻¹ * γ₀ * Pw
  have hδ₁ : (Pw⁻¹ * ι_loc δ₀ * Pw).1 = Matrix.diagonal ![ι t + π₀, ι t - π₀] := by
    have hmul : (ι_loc δ₀).1 * Pw.1 = Pw.1 * Matrix.diagonal ![ι t + π₀, ι t - π₀] := by
      refine Matrix.ext fun i j ↦ ?_
      rw [hδ₀_eq]; change (!![ι t, ι Δ; 1, ι t] * Pw_m) i j =
        (Pw_m * Matrix.diagonal ![ι t + π₀, ι t - π₀]) i j
      fin_cases i <;> fin_cases j <;> simp [Pw_m, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (try rw [hπ₀_sq]) <;> ring
    calc (Pw⁻¹ * ι_loc δ₀ * Pw).1 = Pw⁻¹.1 * ((ι_loc δ₀).1 * Pw.1) := by
          rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]
      _ = Pw⁻¹.1 * (Pw.1 * Matrix.diagonal ![ι t + π₀, ι t - π₀]) := by rw [hmul]
      _ = (Pw⁻¹.1 * Pw.1) * Matrix.diagonal ![ι t + π₀, ι t - π₀] := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal ![ι t + π₀, ι t - π₀] := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hγ₁_diag : ∃ ν₁ ν₂ : (New.LocField w)ˣ,
      γ₁.1 = Matrix.diagonal ![ν₁.1, ν₂.1] ∧
      ι t + π₀ = ν₁.1 * σ ν₂.1 ∧ ι t - π₀ = ν₂.1 * σ ν₁.1 := by
    have hγ₀_comm : γ₀ * ι_loc δ₀ = ι_loc δ₀ * γ₀ := by
      have hγc := γ_mul_incl_eq hσ w hwσ γ δ hnorm
      calc γ₀ * ι_loc δ₀ = P_w⁻¹ * (γ * ι_loc δ) * P_w := by
            simp [γ₀, δ₀, P_w, ι_loc, map_mul, map_inv]; group
        _ = P_w⁻¹ * (ι_loc δ * γ) * P_w := by rw [hγc]
        _ = ι_loc δ₀ * γ₀ := by simp [γ₀, δ₀, P_w, ι_loc, map_mul, map_inv]; group
    have hγ₁_comm : γ₁.1 * Matrix.diagonal ![ι t + π₀, ι t - π₀] =
        Matrix.diagonal ![ι t + π₀, ι t - π₀] * γ₁.1 := by
      rw [← hδ₁]; exact congrArg Units.val (by
        calc γ₁ * (Pw⁻¹ * ι_loc δ₀ * Pw) = Pw⁻¹ * (γ₀ * ι_loc δ₀) * Pw := by
              dsimp only [γ₁]; group
          _ = Pw⁻¹ * (ι_loc δ₀ * γ₀) * Pw := by rw [hγ₀_comm]
          _ = (Pw⁻¹ * ι_loc δ₀ * Pw) * γ₁ := by dsimp only [γ₁]; group)
    have hdiff_π : ι t + π₀ ≠ ι t - π₀ := fun heq ↦ hπ₀_ne (by
      have h2p : 2 * π₀ = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2p).resolve_left h2_ne_w)
    have h01 : γ₁.1 0 1 = 0 := by
      have h := congrFun (congrFun hγ₁_comm 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      have hm : γ₁.1 0 1 * ((ι t + π₀) - (ι t - π₀)) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hdiff_π)
    have h10 : γ₁.1 1 0 = 0 := by
      have h := congrFun (congrFun hγ₁_comm 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      have hm : γ₁.1 1 0 * ((ι t + π₀) - (ι t - π₀)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hdiff_π)
    have h00_ne : γ₁.1 0 0 ≠ 0 := fun h0 ↦ γ₁.det.ne_zero (by
      change γ₁.1.det = 0; rw [Matrix.det_fin_two, h0, h10]; ring)
    have h11_ne : γ₁.1 1 1 ≠ 0 := fun h0 ↦ γ₁.det.ne_zero (by
      change γ₁.1.det = 0; rw [Matrix.det_fin_two, h0, h01]; ring)
    have hw₀_inv : w₀⁻¹ = w₀ := Units.ext (Matrix.ext fun i j ↦ by
      rw [show w₀⁻¹.1 = !![0, 1; 1, 0] from Matrix.inv_eq_right_inv (Matrix.ext fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])]
      rfl)
    have hnorm₁ : Pw⁻¹ * ι_loc δ₀ * Pw = γ₁ * (w₀ * σ_loc γ₁ * w₀⁻¹) := by
      have hσPw_inv : (σ_loc Pw)⁻¹ = w₀⁻¹ * Pw⁻¹ := by rw [hσPw, mul_inv_rev]
      calc Pw⁻¹ * ι_loc δ₀ * Pw = Pw⁻¹ * (γ₀ * σ_loc γ₀) * Pw := by rw [hnorm₀]
        _ = (Pw⁻¹ * γ₀ * Pw) * (Pw⁻¹ * σ_loc γ₀ * Pw) := by group
        _ = γ₁ * (w₀ * ((w₀⁻¹ * Pw⁻¹) * σ_loc γ₀ * (Pw * w₀)) * w₀⁻¹) := by
            dsimp only [γ₁]; group
        _ = γ₁ * (w₀ * ((σ_loc Pw)⁻¹ * σ_loc γ₀ * σ_loc Pw) * w₀⁻¹) := by rw [← hσPw, ← hσPw_inv]
        _ = γ₁ * (w₀ * σ_loc γ₁ * w₀⁻¹) := by rw [← map_inv, ← map_mul, ← map_mul]
    have hw₀_conj : ∀ d₁ d₂ : New.LocField w,
        (w₀.1 * Matrix.diagonal ![d₁, d₂] * w₀⁻¹.1) = Matrix.diagonal ![d₂, d₁] := by
      intro d₁ d₂; rw [hw₀_inv]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [w₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    have hγ₁_mat : γ₁.1 = Matrix.diagonal ![γ₁.1 0 0, γ₁.1 1 1] := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    have hσγ₁_mat : (σ_loc γ₁).1 = Matrix.diagonal ![σ (γ₁.1 0 0), σ (γ₁.1 1 1)] := by
      refine Matrix.ext fun i j ↦ ?_
      change σ (γ₁.1 i j) = _
      rw [hγ₁_mat]; fin_cases i <;> fin_cases j <;> simp
    refine ⟨Units.mk0 (γ₁.1 0 0) h00_ne, Units.mk0 (γ₁.1 1 1) h11_ne, hγ₁_mat, ?_, ?_⟩
    · have h00 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 0 0) hnorm₁
      rw [hδ₁] at h00
      simp only [Units.val_mul] at h00
      rw [hσγ₁_mat, hw₀_conj, hγ₁_mat] at h00
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    · have h11 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 1 1) hnorm₁
      rw [hδ₁] at h11
      simp only [Units.val_mul] at h11
      rw [hσγ₁_mat, hw₀_conj, hγ₁_mat] at h11
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11
  obtain ⟨ν₁, ν₂, hγ₁_eq, hν₁_norm, hν₂_norm⟩ := hγ₁_diag
  have hν_not_range : (ν₁ : New.LocField w) / (ν₂ : New.LocField w) ∉ Set.range ι := by
    rintro ⟨r₀, hr₀⟩
    have hσ_ratio : σ ((ν₁ : New.LocField w) / (ν₂ : New.LocField w)) =
        (ν₁ : New.LocField w) / (ν₂ : New.LocField w) := by
      rw [← hr₀, locMap_gal_comp_incl]
    rw [map_div₀] at hσ_ratio
    have heq_cross : (ν₁ : New.LocField w) * σ (ν₂ : New.LocField w) =
        (ν₂ : New.LocField w) * σ (ν₁ : New.LocField w) := by
      field_simp [ν₂.ne_zero, ((map_ne_zero σ).mpr ν₂.ne_zero)] at hσ_ratio
      linear_combination -hσ_ratio
    rw [← hν₁_norm, ← hν₂_norm] at heq_cross
    exact hπ₀_ne ((mul_eq_zero.mp (show 2 * π₀ = 0 by linear_combination heq_cross)).resolve_left h2_ne_w)
  obtain ⟨⟨a_r, b_r⟩, hr_eq, -⟩ :=
    locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ ((ν₁ : New.LocField w) / (ν₂ : New.LocField w))
  change (ν₁ : New.LocField w) / (ν₂ : New.LocField w) = ι a_r + ι b_r * (π : New.LocField w) at hr_eq
  have hb_r_ne : b_r ≠ 0 := fun h0 ↦ hν_not_range ⟨a_r, by rw [hr_eq, h0, map_zero, zero_mul, add_zero]⟩
  have h_sub_ge : ∀ c : New.LocField w,
      Valued.v (b_r) ^ 2 * WithZero.exp (-1) * Valued.v (ν₂ : New.LocField w) ≤
        Valued.v ((ν₁ : New.LocField w) - (ν₂ : New.LocField w) * (c * σ c)) := by
    intro c
    have hfix : σ (c * σ c) = c * σ c := by
      rw [map_mul, locMap_gal_sq hσ w hwσ, mul_comm]
    obtain ⟨u₀, hu₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hfix
    have hsub : (ν₁ : New.LocField w) - (ν₂ : New.LocField w) * (c * σ c) =
        (ν₂ : New.LocField w) * (ι (a_r - u₀) + ι b_r * (π : New.LocField w)) := by
      rw [map_sub, hu₀]
      have h1 : (ν₁ : New.LocField w) / (ν₂ : New.LocField w) - (c * σ c) =
          ι a_r - (c * σ c) + ι b_r * (π : New.LocField w) := by rw [hr_eq]; ring
      have h2 := congrArg ((ν₂ : New.LocField w) * ·) h1
      field_simp [ν₂.ne_zero] at h2
      linear_combination h2
    rw [hsub, map_mul, v_locMap_add_anti w hram hπv, mul_comm (Valued.v (ν₂ : New.LocField w))]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  have hlow_ne : Valued.v b_r ^ 2 * WithZero.exp (-1) * Valued.v (ν₂ : New.LocField w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Valued.v.zero_iff.not.mpr hb_r_ne))
      WithZero.exp_ne_zero) (Valued.v.zero_iff.not.mpr ν₂.ne_zero)
  obtain ⟨k_low, hk_low⟩ := WithZero.ne_zero_iff_exists.mp hlow_ne
  obtain ⟨k_ν₂, hk_ν₂⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ν₂.ne_zero)
  refine ⟨Pw, ν₁, ν₂, k_low, k_ν₂, hσPw, hγ₁_eq, ?_, hk_ν₂.symm, fun c ↦ hk_low.symm ▸ h_sub_ge c⟩
  intro d₁ d₂
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change ((glDiagUnit w d₁ d₂).1 * (Pw⁻¹ * ι_loc δ₀ * Pw).1) i j =
    ((Pw⁻¹ * ι_loc δ₀ * Pw).1 * (glDiagUnit w d₁ d₂).1) i j
  rw [hδ₁]
  fin_cases i <;> fin_cases j <;>
    simp [glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
