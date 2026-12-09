module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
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

omit [Algebra F New.Ω] in
lemma elliptic_twisted_E1_anti_v (v : New.FinPlace F) {ϖ : (New.LocField v)ˣ}
    (hϖv : Valued.v (ϖ : New.LocField v) = WithZero.exp (-1))
    (x y : New.LocField v) :
    Valued.v (x ^ 2 + (ϖ : New.LocField v) * y ^ 2) =
      max (Valued.v x ^ 2) (Valued.v y ^ 2 * WithZero.exp (-1)) := by
  by_cases hx0 : x = 0
  · simp [hx0, hϖv, mul_comm]
  · by_cases hy0 : y = 0
    · simp [hy0]
    · have hne : Valued.v (x ^ 2) ≠ Valued.v ((ϖ : New.LocField v) * y ^ 2) := by
        intro heq
        obtain ⟨rx, hrx⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
        obtain ⟨ry, hry⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hy0)
        rw [map_pow, map_mul, map_pow, hϖv, ← hrx, ← hry, WithZero.exp, ← WithZero.coe_pow,
          ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_inj] at heq
        have hlog := congrArg Multiplicative.toAdd heq
        simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
        omega
      rw [Valued.v.map_add_of_distinct_val hne, map_pow, map_mul, map_pow, hϖv, mul_comm (WithZero.exp (-1))]

lemma elliptic_twisted_E1_exists_Pw {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (h2_ne_w : (2 : New.LocField w) ≠ 0)
    (k : ℕ) {t Δ : New.LocField (w.below F)}
    (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    {π₀ : New.LocField w} (hπ₀_sq : New.locMap (algebraMap F (quadExtField F d)) rfl Δ = π₀ ^ 2)
    (hπ₀_ne : π₀ ≠ 0)
    (hπ₀_σ : New.locMap (quadExtGalAut F d).toRingHom hwσ π₀ = -π₀) :
    ∃ Pw : GL (Fin 2) (New.LocField w),
      (Pw⁻¹ * γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) Pw).1 =
        !![0, New.locMap (algebraMap F (quadExtField F d)) rfl t + π₀; 1, 0] := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let Pw0 : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.mk'' !![π₀, -π₀; 1, 1] (by
    rw [Matrix.det_fin_two_of]; simp [show π₀ - -π₀ = 2 * π₀ by ring, h2_ne_w, hπ₀_ne])
  let D₀ : GL (Fin 2) (New.LocField w) := Pw0⁻¹ * γ₀ * Pw0
  let S_swap : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by
    rw [Matrix.det_fin_two_of]; simp)
  have hPw0_σ : σ_loc Pw0 = Pw0 * S_swap := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [Units.val_mul]
    dsimp only [σ_loc, Pw0, S_swap, Matrix.GeneralLinearGroup.map]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change σ π₀ = -π₀; exact hπ₀_σ
    · change -σ π₀ = π₀; rw [hπ₀_σ, neg_neg]
  have hδ₀_diag : Pw0⁻¹ * ι_loc δ₀ * Pw0 =
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![ι t + π₀, ι t - π₀]) (by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact isUnit_iff_ne_zero.mpr (by
          rw [show (ι t + π₀) * (ι t - π₀) = ι (t ^ 2 - Δ) by
            rw [map_sub, map_pow, hπ₀_sq]; ring]
          exact fun h0 ↦ (Valued.v.zero_iff.not.mp (hdet_v ▸ WithZero.exp_ne_zero))
            (ι.injective (by simpa using h0)))) := by
    apply Units.ext
    have hmul : (ι_loc δ₀).1 * Pw0.1 = Pw0.1 * Matrix.diagonal ![ι t + π₀, ι t - π₀] := by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j
      · simp [ι_loc, hδ₀, Pw0, Matrix.mul_apply, Fin.sum_univ_two]
        calc ι t * π₀ + ι Δ = ι t * π₀ + π₀ ^ 2 := by rw [hπ₀_sq]
          _ = π₀ * (ι t + π₀) := by ring
      · simp [ι_loc, hδ₀, Pw0, Matrix.mul_apply, Fin.sum_univ_two]
        calc -(ι t * π₀) + ι Δ = -(ι t * π₀) + π₀ ^ 2 := by rw [hπ₀_sq]
          _ = -(π₀ * (ι t - π₀)) := by ring
      · simp [ι_loc, hδ₀, Pw0, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
      · simp [ι_loc, hδ₀, Pw0, Matrix.mul_apply, Fin.sum_univ_two]; ring
    calc (Pw0⁻¹ * ι_loc δ₀ * Pw0).1 = Pw0⁻¹.1 * ((ι_loc δ₀).1 * Pw0.1) := by
          rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]
      _ = Pw0⁻¹.1 * (Pw0.1 * Matrix.diagonal ![ι t + π₀, ι t - π₀]) := by rw [hmul]
      _ = (Pw0⁻¹ * Pw0).1 * Matrix.diagonal ![ι t + π₀, ι t - π₀] := by
          rw [← Matrix.mul_assoc, Units.val_mul]
      _ = Matrix.diagonal ![ι t + π₀, ι t - π₀] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hγ₀_comm : γ₀ * ι_loc δ₀ = ι_loc δ₀ * γ₀ := γ_mul_incl_eq hσ w hwσ γ₀ δ₀ hnorm₀
  have hD₀_comm : D₀.1 * Matrix.diagonal ![ι t + π₀, ι t - π₀] =
      Matrix.diagonal ![ι t + π₀, ι t - π₀] * D₀.1 := by
    have hc : D₀ * (Pw0⁻¹ * ι_loc δ₀ * Pw0) = (Pw0⁻¹ * ι_loc δ₀ * Pw0) * D₀ := by
      calc D₀ * (Pw0⁻¹ * ι_loc δ₀ * Pw0) = Pw0⁻¹ * (γ₀ * ι_loc δ₀) * Pw0 := by
            dsimp only [D₀]; group
        _ = Pw0⁻¹ * (ι_loc δ₀ * γ₀) * Pw0 := by rw [hγ₀_comm]
        _ = _ := by dsimp only [D₀]; group
    have hval := congrArg Units.val hc
    rwa [Units.val_mul, Units.val_mul, hδ₀_diag] at hval
  have hD₀_01 : D₀.1 0 1 = 0 := by
    have h01 := congrFun (congrFun hD₀_comm 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    have hdiff_ne : (ι t - π₀) - (ι t + π₀) ≠ 0 := by
      rw [show (ι t - π₀) - (ι t + π₀) = -(2 * π₀) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero h2_ne_w hπ₀_ne)
    exact (mul_eq_zero.mp (by linear_combination h01 : D₀.1 0 1 * ((ι t - π₀) - (ι t + π₀)) = 0)).resolve_right hdiff_ne
  have hD₀_10 : D₀.1 1 0 = 0 := by
    have h10 := congrFun (congrFun hD₀_comm 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10
    have hdiff_ne : (ι t + π₀) - (ι t - π₀) ≠ 0 := by
      rw [show (ι t + π₀) - (ι t - π₀) = 2 * π₀ by ring]
      exact mul_ne_zero h2_ne_w hπ₀_ne
    exact (mul_eq_zero.mp (by linear_combination h10 : D₀.1 1 0 * ((ι t + π₀) - (ι t - π₀)) = 0)).resolve_right hdiff_ne
  have hD₀_norm : D₀.1 0 0 * σ (D₀.1 1 1) = ι t + π₀ := by
    have heq : Pw0⁻¹ * ι_loc δ₀ * Pw0 = D₀ * S_swap * σ_loc D₀ * S_swap := by
      have hS_inv : S_swap⁻¹ = S_swap := by
        refine inv_eq_iff_mul_eq_one.mpr ?_
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        rw [Units.val_mul, Units.val_one]
        fin_cases i <;> fin_cases j <;> simp [S_swap, Matrix.mul_apply, Fin.sum_univ_two]
      have hσ_D₀ : σ_loc D₀ = S_swap⁻¹ * (Pw0⁻¹ * σ_loc γ₀ * Pw0) * S_swap := by
        dsimp only [D₀]; rw [map_mul, map_mul, map_inv, hPw0_σ]; group
      calc Pw0⁻¹ * ι_loc δ₀ * Pw0 = Pw0⁻¹ * (γ₀ * σ_loc γ₀) * Pw0 := by rw [hnorm₀]
        _ = D₀ * (Pw0⁻¹ * σ_loc γ₀ * Pw0) := by dsimp only [D₀]; group
        _ = D₀ * (S_swap * σ_loc D₀ * S_swap⁻¹) := by rw [hσ_D₀]; group
        _ = _ := by rw [hS_inv]; group
    have h00 := congrFun (congrFun (congrArg (fun x : GL (Fin 2) (New.LocField w) ↦ x.1) heq) 0) 0
    rw [hδ₀_diag] at h00
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hD₀_01] at h00
    have hS00 : S_swap.1 0 0 = 0 := rfl
    have hS01 : S_swap.1 0 1 = 1 := rfl
    have hS10 : S_swap.1 1 0 = 1 := rfl
    have hS11 : S_swap.1 1 1 = 0 := rfl
    have hσ11 : (σ_loc D₀).1 1 1 = σ (D₀.1 1 1) := rfl
    have hσ01 : (σ_loc D₀).1 0 1 = σ (D₀.1 0 1) := rfl
    have hσ10 : (σ_loc D₀).1 1 0 = σ (D₀.1 1 0) := rfl
    simp [hS00, hS01, hS10, hS11, hσ11, hσ01, hσ10, hD₀_01, hD₀_10] at h00
    exact h00.symm
  have hD₀_11_ne : D₀.1 1 1 ≠ 0 := fun h0 ↦ D₀.det.ne_zero (by
    change D₀.1.det = 0; rw [Matrix.det_fin_two, h0, hD₀_01]; ring)
  let μ₂ : (New.LocField w)ˣ := Units.mk0 (σ (D₀.1 1 1)) (map_zero σ ▸ σ.injective.ne hD₀_11_ne)
  let Pw : GL (Fin 2) (New.LocField w) := Pw0 * glDiagUnit w μ₂⁻¹ 1
  refine ⟨Pw, ?_⟩
  have hdiag_inv : (glDiagUnit w μ₂⁻¹ 1)⁻¹ = glDiagUnit w μ₂ 1 := by
    refine inv_eq_iff_mul_eq_one.mpr ?_
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [Units.val_mul, Units.val_one]
    fin_cases i <;> fin_cases j <;> simp [glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ_diag : σ_loc (glDiagUnit w μ₂⁻¹ 1) =
      glDiagUnit w (Units.mk0 (D₀.1 1 1) hD₀_11_ne)⁻¹ 1 := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    dsimp only [glDiagUnit, σ_loc, Matrix.GeneralLinearGroup.map]
    fin_cases i <;> fin_cases j <;> simp
    dsimp only [μ₂]; rw [Units.val_mk0]; exact locMap_gal_sq hσ w hwσ _
  have h_eq : Pw⁻¹ * γ₀ * σ_loc Pw =
      (glDiagUnit w μ₂ 1) * D₀ * S_swap * glDiagUnit w (Units.mk0 (D₀.1 1 1) hD₀_11_ne)⁻¹ 1 := by
    dsimp only [Pw]; rw [mul_inv_rev, map_mul, hPw0_σ, hdiag_inv, hσ_diag]; simp only [D₀]; group
  rw [h_eq, Units.val_mul, Units.val_mul, Units.val_mul,
    show (glDiagUnit w μ₂ 1).1 = !![(μ₂ : New.LocField w), 0; 0, 1] from rfl,
    show S_swap.1 = !![0, 1; 1, 0] from rfl,
    show (glDiagUnit w (Units.mk0 (D₀.1 1 1) hD₀_11_ne)⁻¹ 1).1 = !![(D₀.1 1 1)⁻¹, 0; 0, 1] from rfl,
    ← Matrix.ext_iff, Fin.forall_fin_two]
  simp_rw [Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, hD₀_01, hD₀_10, μ₂, Units.val_mk0]
  exact ⟨⟨by ring, calc _ = D₀.1 0 0 * σ (D₀.1 1 1) := by ring
            _ = _ := hD₀_norm⟩,
         ⟨calc _ = D₀.1 1 1 * (D₀.1 1 1)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hD₀_11_ne, by ring⟩⟩

lemma elliptic_twisted_E1_conj_mat {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {π : (New.LocField w)ˣ}
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {t : New.LocField (w.below F)} {π₀ : New.LocField w}
    (γ₀ Pw : GL (Fin 2) (New.LocField w))
    (hPw_γ : (Pw⁻¹ * γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) Pw).1 =
      !![0, New.locMap (algebraMap F (quadExtField F d)) rfl t + π₀; 1, 0])
    (ℓ : ℤ) (z : New.LocField w) :
    ((Pw * glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ₀ *
        Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
          (Pw * glUpperBot w (π ^ ℓ) 1 z)).1 =
      !![-((-1 : New.LocField w) ^ ℓ) * z,
         (π : New.LocField w) ^ (-ℓ) * (New.locMap (algebraMap F (quadExtField F d)) rfl t + π₀ -
           z * New.locMap (quadExtGalAut F d).toRingHom hwσ z);
         (-1 : New.LocField w) ^ ℓ * (π : New.LocField w) ^ ℓ,
         New.locMap (quadExtGalAut F d).toRingHom hwσ z] := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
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
  have heq_g : (Pw * glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ₀ * σ_loc (Pw * glUpperBot w (π ^ ℓ) 1 z) =
      (glUpperBot w (π ^ ℓ) 1 z)⁻¹ * (Pw⁻¹ * γ₀ * σ_loc Pw) * σ_loc (glUpperBot w (π ^ ℓ) 1 z) := by
    rw [map_mul]; group
  have hπ_c : (π : New.LocField w) ^ (-ℓ) * (π : New.LocField w) ^ ℓ = 1 := by
    rw [← zpow_add₀ π.ne_zero, neg_add_cancel, zpow_zero]
  rw [heq_g, Units.val_mul, Units.val_mul, hup_inv, hPw_γ, hσ_up, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp_rw [Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  exact ⟨⟨calc _ = -((-1 : New.LocField w) ^ ℓ) * z * ((π : New.LocField w) ^ (-ℓ) * (π : New.LocField w) ^ ℓ) := by ring
            _ = _ := by rw [hπ_c, mul_one],
          by ring⟩,
         ⟨by ring, by ring⟩⟩

def ellipticTwistedE1Valid {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (d_Δ : ℕ) (t : New.LocField (w.below F)) (π₀ : New.LocField w)
    (ℓ : Fin (d_Δ + 1)) (z : New.LocField w) : Prop :=
  Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl t + π₀ -
    z * New.locMap (quadExtGalAut F d).toRingHom hwσ z) ≤ WithZero.exp (-(ℓ.val : ℤ))

lemma elliptic_twisted_E1_norm_basis {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {π : (New.LocField w)ˣ}
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (a b : New.LocField (w.below F)) :
    (New.locMap (algebraMap F (quadExtField F d)) rfl a +
        New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) *
      New.locMap (quadExtGalAut F d).toRingHom hwσ
        (New.locMap (algebraMap F (quadExtField F d)) rfl a +
          New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) =
      New.locMap (algebraMap F (quadExtField F d)) rfl (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2) := by
  let ι : New.LocField (w.below F) →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField (w.below F)) := by
    rw [hϖ, hπσ]; ring
  rw [map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ, map_add, map_mul, map_pow, map_pow]
  linear_combination -((ι b) ^ 2) * hπ2

lemma elliptic_twisted_E1_max_v {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (d_Δ : ℕ) (hd_odd : Odd d_Δ) {π₀ : New.LocField w}
    (hπ₀_v : Valued.v π₀ = WithZero.exp (-(d_Δ : ℤ)))
    (x : New.LocField (w.below F)) :
    Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl x + π₀) =
      max (Valued.v x ^ 2) (WithZero.exp (-(d_Δ : ℤ))) := by
  let ι : New.LocField (w.below F) →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  have hne : Valued.v (ι x) ≠ Valued.v π₀ := by
    intro heq
    rw [v_locMap_ram_eq_sq w hram, hπ₀_v] at heq
    have hx0 : x ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (a := -(d_Δ : ℤ)) (by simpa [h0] using heq.symm)
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hx0)
    rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at heq
    have hlog := congrArg Multiplicative.toAdd heq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    obtain ⟨s, hs⟩ := hd_odd
    omega
  rw [Valued.v.map_add_of_distinct_val hne, v_locMap_ram_eq_sq w hram, hπ₀_v]

lemma elliptic_twisted_E1_valid_ab {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (d_Δ : ℕ) (hd_odd : Odd d_Δ) {t : New.LocField (w.below F)} {π₀ : New.LocField w}
    (hπ₀_v : Valued.v π₀ = WithZero.exp (-(d_Δ : ℤ)))
    {π : (New.LocField w)ˣ}
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ϖ : (New.LocField (w.below F))ˣ}
    (hϖ : New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
      (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w))
    (ℓ : Fin (d_Δ + 1)) (a b : New.LocField (w.below F)) :
    ellipticTwistedE1Valid w hwσ d_Δ t π₀ ℓ
        (New.locMap (algebraMap F (quadExtField F d)) rfl a +
          New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) ↔
      Valued.v (t - (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2)) ≤
        WithZero.exp (-(((ℓ.val + 1) / 2 : ℕ) : ℤ)) := by
  let ι : New.LocField (w.below F) →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  dsimp only [ellipticTwistedE1Valid]
  rw [elliptic_twisted_E1_norm_basis w hwσ hπσ hϖ,
    show ι t + π₀ - ι (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2) =
      ι (t - (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2)) + π₀ by rw [map_sub]; ring,
    elliptic_twisted_E1_max_v w hram d_Δ hd_odd hπ₀_v, max_le_iff,
    and_iff_left (WithZero.exp_le_exp.mpr (by have := ℓ.isLt; omega))]
  constructor
  · intro ha2
    by_contra! hgt
    have hlt2 : WithZero.exp (-(ℓ.val : ℤ)) < Valued.v (t - (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2)) ^ 2 := by
      have hne0 : t - (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2) ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hne0)
      rw [← hr, WithZero.exp, WithZero.coe_lt_coe] at hgt
      have hlog := Multiplicative.toAdd_lt.mpr hgt
      simp only [toAdd_ofAdd] at hlog
      rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
      refine Multiplicative.toAdd_lt.mp ?_
      simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul]
      omega
    exact not_lt_of_ge ha2 hlt2
  · intro hle
    calc Valued.v (t - (a ^ 2 + (ϖ : New.LocField (w.below F)) * b ^ 2)) ^ 2
        ≤ (WithZero.exp (-(((ℓ.val + 1) / 2 : ℕ) : ℤ))) ^ 2 := pow_le_pow_left' hle 2
      _ ≤ WithZero.exp (-(ℓ.val : ℤ)) := by
          simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)

lemma elliptic_twisted_E1_valid_cong {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (d_Δ : ℕ) (t : New.LocField (w.below F)) (π₀ : New.LocField w)
    (ℓ_fin : Fin (d_Δ + 1)) (z₁ z₂ : New.LocField w)
    (hz₁ : Valued.v z₁ ≤ 1) (hz₂ : Valued.v z₂ ≤ 1)
    (hdiff : Valued.v (z₁ - z₂) ≤ WithZero.exp (-(ℓ_fin.val : ℤ))) :
    ellipticTwistedE1Valid w hwσ d_Δ t π₀ ℓ_fin z₁ ↔
      ellipticTwistedE1Valid w hwσ d_Δ t π₀ ℓ_fin z₂ := by
  let ι : New.LocField (w.below F) →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hnorm_diff : Valued.v (z₁ * σ z₁ - z₂ * σ z₂) ≤ WithZero.exp (-(ℓ_fin.val : ℤ)) := by
    rw [show z₁ * σ z₁ - z₂ * σ z₂ = (z₁ - z₂) * σ z₁ + z₂ * σ (z₁ - z₂) by rw [map_sub]; ring]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hσv]
      exact (mul_le_mul_of_nonneg_left hz₁ zero_le).trans (by rw [mul_one]; exact hdiff)
    · rw [map_mul, hσv]
      exact (mul_le_mul_of_nonneg_right hz₂ zero_le).trans (by rw [one_mul]; exact hdiff)
  constructor <;> intro hv
  · dsimp only [ellipticTwistedE1Valid] at hv ⊢
    rw [show ι t + π₀ - z₂ * σ z₂ = (ι t + π₀ - z₁ * σ z₁) + (z₁ * σ z₁ - z₂ * σ z₂) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hv hnorm_diff)
  · dsimp only [ellipticTwistedE1Valid] at hv ⊢
    rw [show ι t + π₀ - z₁ * σ z₁ = (ι t + π₀ - z₂ * σ z₂) - (z₁ * σ z₁ - z₂ * σ z₂) by ring, sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans (max_le hv (by rw [Valuation.map_neg]; exact hnorm_diff))

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
