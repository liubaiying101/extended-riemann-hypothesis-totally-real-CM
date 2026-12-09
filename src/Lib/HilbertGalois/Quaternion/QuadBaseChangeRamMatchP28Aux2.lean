module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP28Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section CentralizerAndFiniteness
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_twistedDC_split {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (S : Set (GL (Fin 2) (New.LocField w))) (hS : IsCompact S)
    (hsq : IsSquare (δ.1.trace ^ 2 - 4 * δ.1.det)) :
    {q : DoubleCoset.Quotient (twistedCentralizer w hwσ γ : Set _) (New.localIntGL (Fin 2) w : Set _) |
      q.out⁻¹ * γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out ∈ S}.Finite := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let K_w := New.localIntGL (Fin 2) w
  let Z_γ := twistedCentralizer w hwσ γ
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  obtain ⟨π, hπv, hπσ⟩ := exists_anti_uniformizer hd.pos hd8 hσ w hwσ hram
  let ϖ_v := New.uniformizer v
  let ϖ_w := New.uniformizer w
  let u_π : (New.LocField w)ˣ := π * ϖ_w⁻¹
  have huπ_v : Valued.v (u_π : New.LocField w) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hπv, New.v_uniformizer w,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  obtain ⟨s, hs⟩ := hsq
  rw [← sq] at hs
  obtain ⟨P, lam₁, lam₂, hdiff, hP_eq⟩ := exists_diag_of_split δ hreg hs
  let P_w : GL (Fin 2) (New.LocField w) := ι_loc P
  let S₀ : Set (GL (Fin 2) (New.LocField w)) := (K_w : Set _) * S * (K_w : Set _)
  have hS₀ : IsCompact S₀ :=
    ((New.isCompact_localIntGL w).mul hS).mul (New.isCompact_localIntGL w)
  obtain ⟨N, hN⟩ := compact_entry_bound w hS₀
  let γ₀ : GL (Fin 2) (New.LocField w) := P_w⁻¹ * γ * P_w
  have hγ₀_diag : ∃ μ₁ μ₂ : (New.LocField w)ˣ,
      γ₀.1 = Matrix.diagonal ![μ₁.1, μ₂.1] ∧ ι lam₁ = μ₁.1 * σ μ₁.1 ∧ ι lam₂ = μ₂.1 * σ μ₂.1 := by
    have hγ_comm := γ_mul_incl_eq hσ w hwσ γ δ hnorm
    have hγ₀_comm : γ₀.1 * (P_w⁻¹ * ι_loc δ * P_w).1 = (P_w⁻¹ * ι_loc δ * P_w).1 * γ₀.1 := by
      have h1 : γ₀ * (P_w⁻¹ * ι_loc δ * P_w) = (P_w⁻¹ * ι_loc δ * P_w) * γ₀ := by
        calc γ₀ * (P_w⁻¹ * ι_loc δ * P_w) = P_w⁻¹ * (γ * ι_loc δ) * P_w := by
              dsimp only [γ₀]; group
          _ = P_w⁻¹ * (ι_loc δ * γ) * P_w := by rw [hγ_comm]
          _ = (P_w⁻¹ * ι_loc δ * P_w) * γ₀ := by dsimp only [γ₀]; group
      exact congrArg Units.val h1
    have hδ₀ : (P_w⁻¹ * ι_loc δ * P_w).1 = Matrix.diagonal ![ι lam₁, ι lam₂] := by
      have h1 : P_w⁻¹ * ι_loc δ * P_w = ι_loc (P⁻¹ * δ * P) := by
        simp only [P_w, map_mul, map_inv]
      rw [h1]
      refine Matrix.ext fun i j ↦ ?_
      change ι ((P⁻¹ * δ * P).1 i j) = (Matrix.diagonal ![ι lam₁, ι lam₂]) i j
      rw [hP_eq]
      fin_cases i <;> fin_cases j <;> simp
    rw [hδ₀] at hγ₀_comm
    have hιdiff : ι lam₁ ≠ ι lam₂ := fun heq ↦ hdiff (ι.injective heq)
    have h01 : γ₀.1 0 1 = 0 := by
      have h := congrFun (congrFun hγ₀_comm 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      have hm : γ₀.1 0 1 * (ι lam₁ - ι lam₂) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hιdiff)
    have h10 : γ₀.1 1 0 = 0 := by
      have h := congrFun (congrFun hγ₀_comm 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h
      have hm : γ₀.1 1 0 * (ι lam₁ - ι lam₂) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hιdiff)
    have h00_ne : γ₀.1 0 0 ≠ 0 := fun h0 ↦ γ₀.det.ne_zero (by
      change γ₀.1.det = 0; rw [Matrix.det_fin_two, h0, h10]; ring)
    have h11_ne : γ₀.1 1 1 ≠ 0 := fun h0 ↦ γ₀.det.ne_zero (by
      change γ₀.1.det = 0; rw [Matrix.det_fin_two, h0, h01]; ring)
    have hnorm₀ : P_w⁻¹ * ι_loc δ * P_w = γ₀ * σ_loc γ₀ := by
      have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
      calc P_w⁻¹ * ι_loc δ * P_w = P_w⁻¹ * (γ * σ_loc γ) * P_w := by rw [hnorm]
        _ = (P_w⁻¹ * γ * P_w) * (P_w⁻¹ * σ_loc γ * P_w) := by group
        _ = γ₀ * ((σ_loc P_w)⁻¹ * σ_loc γ * σ_loc P_w) := by rw [hσP]
        _ = γ₀ * σ_loc γ₀ := by rw [← map_inv, ← map_mul, ← map_mul]
    refine ⟨Units.mk0 (γ₀.1 0 0) h00_ne, Units.mk0 (γ₀.1 1 1) h11_ne, ?_, ?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    · have h00 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 0 0) hnorm₀
      rw [show (P_w⁻¹ * ι_loc δ * P_w).1 = Matrix.diagonal ![ι lam₁, ι lam₂] from hδ₀,
        Units.val_mul] at h00
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, σ_loc,
        Matrix.GeneralLinearGroup.map] at h00
      exact h00
    · have h11 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 1 1) hnorm₀
      rw [show (P_w⁻¹ * ι_loc δ * P_w).1 = Matrix.diagonal ![ι lam₁, ι lam₂] from hδ₀,
        Units.val_mul] at h11
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, σ_loc,
        Matrix.GeneralLinearGroup.map] at h11
      exact h11
  obtain ⟨μ₁, μ₂, hγ₀_eq, hμ₁_norm, hμ₂_norm⟩ := hγ₀_diag
  obtain ⟨k_diff, hk_diff⟩ := WithZero.ne_zero_iff_exists.mp
    (Valued.v.zero_iff.not.mpr (sub_ne_zero.mpr (fun heq ↦ hdiff (ι.injective heq))))
  have hμ₁_ne : Valued.v (μ₁ : New.LocField w) ≠ 0 := Valued.v.zero_iff.not.mpr μ₁.ne_zero
  have hμ₂_ne : Valued.v (μ₂ : New.LocField w) ≠ 0 := Valued.v.zero_iff.not.mpr μ₂.ne_zero
  obtain ⟨k₁, hk₁⟩ := WithZero.ne_zero_iff_exists.mp hμ₁_ne
  obtain ⟨k₂, hk₂⟩ := WithZero.ne_zero_iff_exists.mp hμ₂_ne
  let B : ℤ := max (Multiplicative.toAdd k₂ + (N : ℤ) + 1) (Multiplicative.toAdd k₁ + (N : ℤ) + 1) -
    Multiplicative.toAdd k_diff + 2
  refine finite_doubleCoset_of_upperTri_bounds w Z_γ P_w {0, 1} {0, 1} B _ fun q hq ↦ ?_
  obtain ⟨b, k, hb10, hk_mem, hbk⟩ := exists_upperTri_mul_K w (P_w⁻¹ * q.out)
  have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  obtain ⟨m₀, ε₀, u₀, hε₀, hu₀_v, hy₀_eq⟩ :=
    finite_twistedDC_val_even_odd_decomp w hram π hπv (Units.mk0 (b.1 0 0) hb00_ne)
  obtain ⟨m₁, ε₁, u₁, hε₁, hu₁_v, hy₁_eq⟩ :=
    finite_twistedDC_val_even_odd_decomp w hram π hπv (Units.mk0 (b.1 1 1) hb11_ne)
  let D_v := glDiagUnit v (ϖ_v ^ m₀) (ϖ_v ^ m₁)
  let z : GL (Fin 2) (New.LocField w) := P_w * ι_loc D_v * P_w⁻¹
  have hz_mem : z ∈ Z_γ := by
    refine finite_twistedDC_mem_Zγ hσ w hwσ γ δ hreg hnorm z ?_ ?_
    · dsimp only [z, P_w]
      rw [map_mul, map_mul, map_inv, gl_map_gal_comp_incl w hwσ P, gl_map_gal_comp_incl w hwσ D_v]
    · have hcomm_δ : D_v * (P⁻¹ * δ * P) = (P⁻¹ * δ * P) * D_v := by
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        change (D_v.1 * (P⁻¹ * δ * P).1) i j = ((P⁻¹ * δ * P).1 * D_v.1) i j
        rw [hP_eq]
        fin_cases i <;> fin_cases j <;>
          simp [D_v, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      have hcomm_ι : ι_loc D_v * (P_w⁻¹ * ι_loc δ * P_w) = (P_w⁻¹ * ι_loc δ * P_w) * ι_loc D_v := by
        have h1 := congrArg ι_loc hcomm_δ
        simpa [P_w, map_mul, map_inv] using h1
      calc z * ι_loc δ = P_w * (ι_loc D_v * (P_w⁻¹ * ι_loc δ * P_w)) * P_w⁻¹ := by
            dsimp only [z]; group
        _ = P_w * ((P_w⁻¹ * ι_loc δ * P_w) * ι_loc D_v) * P_w⁻¹ := by rw [hcomm_ι]
        _ = ι_loc δ * z := by dsimp only [z]; group
  let D_u := glDiagUnit w u₀ u₁
  have hDu_mem : D_u ∈ K_w := glDiagUnit_mem w hu₀_v hu₁_v
  let x_raw : New.LocField w :=
    ι ((ϖ_v ^ (-m₀) : (New.LocField v)ˣ).1) * b.1 0 1 * (u₁ : New.LocField w)⁻¹
  let b_π := glUpperBot w (π ^ ε₀) (π ^ ε₁) x_raw
  have hb_eq : b = ι_loc D_v * b_π * D_u := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    have h00 : b.1 0 0 = ι ((ϖ_v ^ m₀ : (New.LocField v)ˣ).1) * (π ^ ε₀ : (New.LocField w)ˣ).1 *
        (u₀ : New.LocField w) := by
      simpa [Units.val_mul, Units.coe_map] using congrArg Units.val hy₀_eq
    have h11 : b.1 1 1 = ι ((ϖ_v ^ m₁ : (New.LocField v)ˣ).1) * (π ^ ε₁ : (New.LocField w)ˣ).1 *
        (u₁ : New.LocField w) := by
      simpa [Units.val_mul, Units.coe_map] using congrArg Units.val hy₁_eq
    fin_cases i <;> fin_cases j <;>
      simp [D_v, b_π, D_u, glDiagUnit, glUpperBot, ι_loc, Matrix.GeneralLinearGroup.map,
        Matrix.mul_apply, Fin.sum_univ_two, hb10, h00, h11, x_raw]
    field_simp [(map_ne_zero ι).mpr ϖ_v.ne_zero, u₁.ne_zero]
  have hconj_mem : b_π⁻¹ * γ₀ * σ_loc b_π ∈ S₀ := by
    have hzγ : z⁻¹ * γ * σ_loc z = γ := by
      have hcz : z * γ * (σ_loc z)⁻¹ = γ := hz_mem
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by
            conv_lhs => rw [← hcz]
        _ = γ := by group
    have hq2 : q.out * (D_u * k)⁻¹ = z * (P_w * b_π) := by
      calc q.out * (D_u * k)⁻¹ = P_w * (b * k) * k⁻¹ * D_u⁻¹ := by rw [← hbk]; group
        _ = P_w * ((ι_loc D_v * b_π * D_u) * D_u⁻¹) := by rw [hb_eq]; group
        _ = (P_w * ι_loc D_v * P_w⁻¹) * (P_w * b_π) := by group
        _ = z * (P_w * b_π) := rfl
    have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
    have heq : b_π⁻¹ * γ₀ * σ_loc b_π =
        (D_u * k) * (q.out⁻¹ * γ * σ_loc q.out) * (σ_loc (D_u * k))⁻¹ := by
      calc b_π⁻¹ * γ₀ * σ_loc b_π
          = (P_w * b_π)⁻¹ * γ * σ_loc (P_w * b_π) := by
              dsimp only [γ₀]; rw [map_mul, hσP]; group
        _ = (P_w * b_π)⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc (P_w * b_π) := by
              conv_lhs => rw [← hzγ]
        _ = (z * (P_w * b_π))⁻¹ * γ * σ_loc (z * (P_w * b_π)) := by
              rw [map_mul σ_loc z (P_w * b_π)]; group
        _ = (q.out * (D_u * k)⁻¹)⁻¹ * γ * σ_loc (q.out * (D_u * k)⁻¹) := by rw [← hq2]
        _ = (D_u * k) * (q.out⁻¹ * γ * σ_loc q.out) * (σ_loc (D_u * k))⁻¹ := by
              rw [map_mul, map_inv]; group
    rw [heq]
    let k₁ := D_u * k
    have hk₁ : k₁ ∈ K_w := K_w.mul_mem hDu_mem hk_mem
    have hk₂ : (σ_loc k₁)⁻¹ ∈ K_w := K_w.inv_mem (finite_twistedDC_σ_Kw w hwσ k₁ hk₁)
    exact ⟨k₁ * (q.out⁻¹ * γ * σ_loc q.out),
      ⟨k₁, hk₁, q.out⁻¹ * γ * σ_loc q.out, hq, rfl⟩,
      (σ_loc k₁)⁻¹, hk₂, rfl⟩
  let sg : New.LocField w := if ε₁ = 0 then 1 else -1
  have h01_entry : (b_π⁻¹ * γ₀ * σ_loc b_π).1 0 1 =
      ((π ^ ε₀ : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
        ((μ₁ : New.LocField w) * σ x_raw - sg * (μ₂ : New.LocField w) * x_raw) := by
    have hb_inv : b_π⁻¹.1 = !![((π ^ ε₀ : (New.LocField w)ˣ) : New.LocField w)⁻¹,
        -x_raw * ((π ^ ε₀ : (New.LocField w)ˣ) : New.LocField w)⁻¹ *
          ((π ^ ε₁ : (New.LocField w)ˣ) : New.LocField w)⁻¹;
        0, ((π ^ ε₁ : (New.LocField w)ˣ) : New.LocField w)⁻¹] := by
      apply Matrix.inv_eq_right_inv
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Units.val_pow_eq_pow_val, π.ne_zero]
      · field_simp [π.ne_zero]; ring
    rw [Units.val_mul, Units.val_mul, hb_inv, hγ₀_eq]
    simp [b_π, glUpperBot, σ_loc, Matrix.GeneralLinearGroup.map, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    rcases hε₁ with rfl | rfl
    · simp [sg]; ring
    · rw [show σ (π : New.LocField w) = -↑π from hπσ]
      simp [sg]; field_simp [π.ne_zero]
  let Lx : New.LocField w := (μ₁ : New.LocField w) * σ x_raw - sg * (μ₂ : New.LocField w) * x_raw
  have hLx_le : Valued.v Lx ≤ WithZero.exp ((N : ℤ) + 1) := by
    have h01_le : Valued.v ((b_π⁻¹ * γ₀ * σ_loc b_π).1 0 1) ≤ WithZero.exp (N : ℤ) :=
      (hN _ hconj_mem).1 0 1
    rw [h01_entry, map_mul, map_inv₀] at h01_le
    have hπε₀ : Valued.v ((π ^ ε₀ : (New.LocField w)ˣ) : New.LocField w) =
        WithZero.exp (-(ε₀ : ℤ)) := by
      rw [Units.val_pow_eq_pow_val, map_pow, hπv, ← WithZero.exp_nsmul]; simp
    have hmul := mul_le_mul_of_nonneg_left h01_le (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤
      Valued.v ((π ^ ε₀ : (New.LocField w)ˣ) : New.LocField w))
    rw [← mul_assoc, mul_inv_cancel₀ (Valued.v.zero_iff.not.mpr (π ^ ε₀).ne_zero), one_mul,
      hπε₀] at hmul
    calc Valued.v Lx ≤ WithZero.exp (-(ε₀ : ℤ)) * WithZero.exp (N : ℤ) := hmul
      _ = WithZero.exp ((N : ℤ) - (ε₀ : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      _ ≤ WithZero.exp ((N : ℤ) + 1) := WithZero.exp_le_exp.mpr (by omega)
  have hx_raw_eq : (ι lam₁ - ι lam₂) * x_raw =
      sg * σ (μ₂ : New.LocField w) * Lx + (μ₁ : New.LocField w) * σ Lx := by
    have hsg_sq : sg * sg = 1 := by rcases hε₁ with rfl | rfl <;> simp [sg]
    have hσsg : σ sg = sg := by rcases hε₁ with rfl | rfl <;> simp [sg]
    have hσ_idem : ∀ a : New.LocField w, σ (σ a) = a := locMap_gal_sq hσ w hwσ
    simp only [Lx, map_sub, map_mul, hσsg, hσ_idem]
    calc (ι lam₁ - ι lam₂) * x_raw
        = ((μ₁ : New.LocField w) * σ (μ₁ : New.LocField w) -
            (sg * sg) * ((μ₂ : New.LocField w) * σ (μ₂ : New.LocField w))) * x_raw := by
          rw [hsg_sq, one_mul, ← hμ₁_norm, ← hμ₂_norm]
      _ = sg * σ (μ₂ : New.LocField w) * ((μ₁ : New.LocField w) * σ x_raw -
            sg * (μ₂ : New.LocField w) * x_raw) +
          (μ₁ : New.LocField w) * (σ (μ₁ : New.LocField w) * x_raw -
            sg * σ (μ₂ : New.LocField w) * σ x_raw) := by ring
  have hx_raw_le : Valued.v x_raw ≤ WithZero.exp (B - 2) := by
    have hsg_v : Valued.v sg = 1 := by rcases hε₁ with rfl | rfl <;> simp [sg]
    have hterm1 : Valued.v (sg * σ (μ₂ : New.LocField w) * Lx) ≤
        WithZero.exp (Multiplicative.toAdd k₂ + ((N : ℤ) + 1)) := by
      rw [map_mul, map_mul, hsg_v, one_mul, hσv, ← hk₂, WithZero.exp_add]
      exact mul_le_mul' le_rfl hLx_le
    have hterm2 : Valued.v ((μ₁ : New.LocField w) * σ Lx) ≤
        WithZero.exp (Multiplicative.toAdd k₁ + ((N : ℤ) + 1)) := by
      rw [map_mul, hσv, ← hk₁, WithZero.exp_add]
      exact mul_le_mul' le_rfl hLx_le
    have hsum_le : Valued.v ((ι lam₁ - ι lam₂) * x_raw) ≤
        WithZero.exp (max (Multiplicative.toAdd k₂ + (N : ℤ) + 1)
          (Multiplicative.toAdd k₁ + (N : ℤ) + 1)) := by
      rw [hx_raw_eq]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · exact hterm1.trans (WithZero.exp_le_exp.mpr (by omega))
      · exact hterm2.trans (WithZero.exp_le_exp.mpr (by omega))
    rw [map_mul, ← hk_diff] at hsum_le
    calc Valued.v x_raw
        = (k_diff : WithZero (Multiplicative ℤ))⁻¹ * (k_diff * Valued.v x_raw) := by
          rw [← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
      _ ≤ (k_diff : WithZero (Multiplicative ℤ))⁻¹ * WithZero.exp _ :=
          mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = WithZero.exp (B - 2) := by
          simp only [WithZero.exp, ← WithZero.coe_inv, ← WithZero.coe_mul, WithZero.coe_inj]
          apply Multiplicative.toAdd.injective
          simp [B]; omega
  let D_uπ := glDiagUnit w (u_π ^ ε₀) (u_π ^ ε₁)
  have hDuπ_v : ∀ ε : ℕ, Valued.v ((u_π ^ ε : (New.LocField w)ˣ) : New.LocField w) = 1 :=
    fun ε ↦ by rw [Units.val_pow_eq_pow_val, map_pow, huπ_v, one_pow]
  have hDuπ_mem : D_uπ ∈ K_w := glDiagUnit_mem w (hDuπ_v ε₀) (hDuπ_v ε₁)
  let x_fin : New.LocField w := x_raw * ((u_π ^ ε₁ : (New.LocField w)ˣ) : New.LocField w)⁻¹
  have hx_fin_le : Valued.v x_fin ≤ WithZero.exp B := by
    dsimp only [x_fin]
    rw [map_mul, map_inv₀, hDuπ_v ε₁, inv_one, mul_one]
    exact hx_raw_le.trans (WithZero.exp_le_exp.mpr (by omega))
  have hb_π_eq : b_π = glUpperBot w (ϖ_w ^ (ε₀ : ℤ)) (ϖ_w ^ (ε₁ : ℤ)) x_fin * D_uπ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    have hpow (ε : ℕ) : (π ^ ε : (New.LocField w)ˣ).1 =
        ((ϖ_w ^ (ε : ℤ) : (New.LocField w)ˣ) : New.LocField w) *
          ((u_π ^ ε : (New.LocField w)ˣ) : New.LocField w) := by
      have : π ^ ε = ϖ_w ^ (ε : ℤ) * u_π ^ ε := by
        rw [zpow_natCast, ← mul_pow]; congr 1
        apply Units.ext; simp [u_π]
      simpa [Units.val_mul] using congrArg Units.val this
    fin_cases i <;> fin_cases j <;>
      simp [b_π, glUpperBot, D_uπ, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, hpow, x_fin]
  refine ⟨(ε₀ : ℤ), by rcases hε₀ with rfl | rfl <;> simp,
    (ε₁ : ℤ), by rcases hε₁ with rfl | rfl <;> simp, x_fin, hx_fin_le, ?_⟩
  have hq_rep : q.out = z * (P_w * glUpperBot w (ϖ_w ^ (ε₀ : ℤ))
      (ϖ_w ^ (ε₁ : ℤ)) x_fin) * (D_uπ * D_u * k) := by
    calc q.out = P_w * (b * k) := by rw [← hbk]; group
      _ = P_w * (ι_loc D_v * (glUpperBot w (ϖ_w ^ (ε₀ : ℤ)) (ϖ_w ^ (ε₁ : ℤ)) x_fin * D_uπ) *
          D_u * k) := by rw [hb_eq, hb_π_eq]
      _ = z * (P_w * glUpperBot w (ϖ_w ^ (ε₀ : ℤ)) (ϖ_w ^ (ε₁ : ℤ)) x_fin) * (D_uπ * D_u * k) := by
          dsimp only [z]; group
  rw [← DoubleCoset.out_eq' q]
  exact DoubleCoset.eq.mpr ⟨z⁻¹, Z_γ.inv_mem hz_mem, (D_uπ * D_u * k)⁻¹,
    K_w.inv_mem (K_w.mul_mem (K_w.mul_mem hDuπ_mem hDu_mem) hk_mem),
    by rw [hq_rep]; dsimp only [ϖ_w]; group⟩

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
