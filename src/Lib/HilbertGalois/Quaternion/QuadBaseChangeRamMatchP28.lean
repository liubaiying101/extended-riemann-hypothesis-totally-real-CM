module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP28Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP28Aux2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP28Aux3
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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

lemma finite_twistedCentralizer_doubleCoset {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (S : Set (GL (Fin 2) (New.LocField w))) (hS : IsCompact S) :
    {q : DoubleCoset.Quotient (twistedCentralizer w hwσ γ : Set _) (New.localIntGL (Fin 2) w : Set _) |
      q.out⁻¹ * γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out ∈ S}.Finite := by
  by_cases hsq : IsSquare (δ.1.trace ^ 2 - 4 * δ.1.det)
  · exact finite_twistedDC_split hd hd8 hσ w hwσ hram γ δ hreg hnorm S hS hsq
  · let v := w.below F
    let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
    let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map ι
    let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map σ
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ
    have h2w : Valued.v (2 : New.LocField w) = 1 := v_two_eq_one_w hd8 w hram
    have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
      New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
    obtain ⟨π, hπv, _⟩ := exists_anti_uniformizer hd.pos hd8 hσ w hwσ hram
    let ϖ_v := New.uniformizer v
    let ϖ_w := New.uniformizer w
    let u_π : (New.LocField w)ˣ := π * ϖ_w⁻¹
    have huπ_v : Valued.v (u_π : New.LocField w) = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hπv, New.v_uniformizer w,
        mul_inv_cancel₀ WithZero.exp_ne_zero]
    obtain ⟨P, hP_eq⟩ := elliptic_normal_form δ hsq
    let P_w : GL (Fin 2) (New.LocField w) := ι_loc P
    let δ₀ : GL (Fin 2) (New.LocField v) := P⁻¹ * δ * P
    let γ₀ : GL (Fin 2) (New.LocField w) := P_w⁻¹ * γ * P_w
    let t : New.LocField v := δ.1.trace / 2
    let Δ : New.LocField v := (δ.1.trace ^ 2 - 4 * δ.1.det) / 4
    have hΔ_ns : ¬ IsSquare Δ := fun ⟨r, hr⟩ ↦ hsq ⟨2 * r, by
      rw [show δ.1.trace ^ 2 - 4 * δ.1.det = 4 * Δ by dsimp only [Δ]; field_simp, hr]
      ring⟩
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
    have hδ₀_eq : (ι_loc δ₀).1 = !![ι t, ι Δ; 1, ι t] := by
      refine Matrix.ext fun i j ↦ ?_
      change ι (δ₀.1 i j) = (!![ι t, ι Δ; 1, ι t] : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j
      rw [show δ₀.1 = !![t, Δ; 1, t] from hP_eq]
      fin_cases i <;> fin_cases j <;> simp
    have hnorm₀ : ι_loc δ₀ = γ₀ * σ_loc γ₀ := by
      have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
      calc ι_loc δ₀ = P_w⁻¹ * ι_loc δ * P_w := by simp [δ₀, P_w, map_mul, map_inv]
        _ = P_w⁻¹ * (γ * σ_loc γ) * P_w := by rw [hnorm]
        _ = (P_w⁻¹ * γ * P_w) * (P_w⁻¹ * σ_loc γ * P_w) := by group
        _ = γ₀ * ((σ_loc P_w)⁻¹ * σ_loc γ * σ_loc P_w) := by rw [hσP]
        _ = γ₀ * σ_loc γ₀ := by rw [← map_inv, ← map_mul, ← map_mul]
    by_cases hιΔ_sq : IsSquare (ι Δ)
    · exact finite_twistedDC_ell_split hd hd8 hσ w hwσ hram γ δ hreg hnorm S hS P hΔ_ns hP_eq hιΔ_sq
    · let S₁ : Set (GL (Fin 2) (New.LocField w)) := (K_w : Set _) * S * (K_w : Set _)
      have hS₁ : IsCompact S₁ :=
        ((New.isCompact_localIntGL w).mul hS).mul (New.isCompact_localIntGL w)
      obtain ⟨N, hN⟩ := compact_entry_bound w hS₁
      have hιΔ_ns : ¬ IsSquare (ι Δ) := hιΔ_sq
      have hιΔ_ne : ι Δ ≠ 0 := fun h0 ↦ hΔ_ne (ι.injective (by simpa using h0))
      obtain ⟨k_ιΔ, hk_ιΔ⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hιΔ_ne)
      let M2 : ℤ := 2 * (N : ℤ)
      let L_lo : ℤ := Multiplicative.toAdd k_ιΔ - M2 - 1
      let U_hi : ℤ := M2
      let B : ℤ := 2 * M2 + 1
      refine finite_doubleCoset_of_upperTri_bounds w Z_γ P_w
        (Finset.Icc (-U_hi) (-L_lo)) {0, 1} B _ fun q hq ↦ ?_
      obtain ⟨b, k, hb10, hk_mem, hbk⟩ := exists_upperTri_mul_K w (P_w⁻¹ * q.out)
      have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
        change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
      have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
        change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
      obtain ⟨m₂, ε₂, u₂, hε₂, hu₂_v, hy₂_eq⟩ :=
        finite_twistedDC_val_even_odd_decomp w hram π hπv (Units.mk0 (b.1 1 1) hb11_ne)
      let s_v : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ_v ^ m₂)
      let z : GL (Fin 2) (New.LocField w) := ι_loc (P * s_v * P⁻¹)
      have hz_eq : z = P_w * ι_loc s_v * P_w⁻¹ := by
        dsimp only [z, P_w]; simp only [map_mul, map_inv]
      have hz_mem : z ∈ Z_γ := by
        refine finite_twistedDC_mem_Zγ hσ w hwσ γ δ hreg hnorm z
          (gl_map_gal_comp_incl w hwσ (P * s_v * P⁻¹)) ?_
        have hcomm : (P * s_v * P⁻¹) * δ = δ * (P * s_v * P⁻¹) := by
          have h1 : s_v * δ₀ = δ₀ * s_v := by
            apply Units.ext; refine Matrix.ext fun i j ↦ ?_
            change (Matrix.scalar (Fin 2) ((ϖ_v ^ m₂ : (New.LocField v)ˣ) : New.LocField v) * δ₀.1) i j =
              (δ₀.1 * Matrix.scalar (Fin 2) ((ϖ_v ^ m₂ : (New.LocField v)ˣ) : New.LocField v)) i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
          calc (P * s_v * P⁻¹) * δ = P * (s_v * δ₀) * P⁻¹ := by dsimp only [δ₀]; group
            _ = P * (δ₀ * s_v) * P⁻¹ := by rw [h1]
            _ = δ * (P * s_v * P⁻¹) := by dsimp only [δ₀]; group
        simpa [z, map_mul, map_inv] using congrArg ι_loc hcomm
      let b₁ : GL (Fin 2) (New.LocField w) := (ι_loc s_v)⁻¹ * b
      have hs_inv_sv : s_v⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ_v ^ (-m₂)) := by
        apply inv_eq_of_mul_eq_one_right
        rw [show s_v = Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ_v ^ m₂) from rfl, ← map_mul,
          ← zpow_add]
        simp
      have hs_10 : (ι_loc s_v)⁻¹.1 1 0 = 0 := by
        rw [← map_inv, hs_inv_sv]
        change ι ((Matrix.scalar (Fin 2) ((ϖ_v ^ (-m₂) : (New.LocField v)ˣ).1)) 1 0) = 0
        simp
      have hs_11 : (ι_loc s_v)⁻¹.1 1 1 = ι ((ϖ_v ^ (-m₂) : (New.LocField v)ˣ).1) := by
        rw [← map_inv, hs_inv_sv]
        change ι ((Matrix.scalar (Fin 2) ((ϖ_v ^ (-m₂) : (New.LocField v)ˣ).1)) 1 1) = _
        simp
      have hb₁_10 : b₁.1 1 0 = 0 := by
        rw [show b₁ = (ι_loc s_v)⁻¹ * b from rfl, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hs_10, zero_mul, zero_add, hb10, mul_zero]
      have hb₁_00_ne : b₁.1 0 0 ≠ 0 := fun h0 ↦ b₁.det.ne_zero (by
        change b₁.1.det = 0; rw [Matrix.det_fin_two, h0, hb₁_10]; ring)
      have hb₁_11_ne : b₁.1 1 1 ≠ 0 := fun h0 ↦ b₁.det.ne_zero (by
        change b₁.1.det = 0; rw [Matrix.det_fin_two, h0, hb₁_10]; ring)
      have hb₁_11_eq : b₁.1 1 1 = (π ^ ε₂ : (New.LocField w)ˣ).1 * (u₂ : New.LocField w) := by
        have h11_orig := congrArg Units.val hy₂_eq
        change b.1 1 1 = ι ((ϖ_v ^ m₂ : (New.LocField v)ˣ).1) *
            (π ^ ε₂ : (New.LocField w)ˣ).1 * (u₂ : New.LocField w) at h11_orig
        rw [show b₁ = (ι_loc s_v)⁻¹ * b from rfl, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hs_10, zero_mul, zero_add, hs_11, h11_orig,
          ← mul_assoc (ι _), ← mul_assoc (ι _), ← map_mul, Units.val_zpow_eq_zpow_val,
          Units.val_zpow_eq_zpow_val, ← zpow_add₀ ϖ_v.ne_zero, neg_add_cancel, zpow_zero,
          map_one, one_mul]
      have hM_q_mem : b₁⁻¹ * γ₀ * σ_loc b₁ ∈ S₁ := by
        have hzγ : z⁻¹ * γ * σ_loc z = γ := by
          have hcz : z * γ * (σ_loc z)⁻¹ = γ := hz_mem
          calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by
                conv_lhs => rw [← hcz]
            _ = γ := by group
        have hq2 : q.out * k⁻¹ = z * (P_w * b₁) := by
          calc q.out * k⁻¹ = P_w * (b * k) * k⁻¹ := by rw [← hbk]; group
            _ = (P_w * ι_loc s_v * P_w⁻¹) * (P_w * b₁) := by dsimp only [b₁]; group
            _ = z * (P_w * b₁) := by rw [← hz_eq]
        have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
        have heq : b₁⁻¹ * γ₀ * σ_loc b₁ = k * (q.out⁻¹ * γ * σ_loc q.out) * (σ_loc k)⁻¹ := by
          calc b₁⁻¹ * γ₀ * σ_loc b₁
              = (P_w * b₁)⁻¹ * γ * σ_loc (P_w * b₁) := by
                  dsimp only [γ₀]
                  conv_rhs => rw [map_mul σ_loc P_w b₁, hσP]
                  group
            _ = (P_w * b₁)⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc (P_w * b₁) := by
                  conv_lhs => rw [← hzγ]
            _ = (z * (P_w * b₁))⁻¹ * γ * σ_loc (z * (P_w * b₁)) := by
                  rw [map_mul σ_loc z (P_w * b₁)]; group
            _ = (q.out * k⁻¹)⁻¹ * γ * σ_loc (q.out * k⁻¹) := by rw [← hq2]
            _ = k * (q.out⁻¹ * γ * σ_loc q.out) * (σ_loc k)⁻¹ := by
                  rw [map_mul, map_inv]; group
        rw [heq]
        exact ⟨k * (q.out⁻¹ * γ * σ_loc q.out),
          ⟨k, hk_mem, q.out⁻¹ * γ * σ_loc q.out, hq, rfl⟩,
          (σ_loc k)⁻¹, K_w.inv_mem (finite_twistedDC_σ_Kw w hwσ k hk_mem), rfl⟩
      have hconj_bound : ∀ i j : Fin 2,
          Valued.v ((b₁⁻¹ * ι_loc δ₀ * b₁).1 i j) ≤ WithZero.exp M2 := by
        intro i j
        have heq : b₁⁻¹ * ι_loc δ₀ * b₁ =
            (b₁⁻¹ * γ₀ * σ_loc b₁) * σ_loc (b₁⁻¹ * γ₀ * σ_loc b₁) := by
          have hσ_idem : σ_loc (σ_loc b₁) = b₁ := gl_map_gal_sq hσ w hwσ b₁
          calc b₁⁻¹ * ι_loc δ₀ * b₁
              = b₁⁻¹ * (γ₀ * σ_loc γ₀) * b₁ := by rw [hnorm₀]
            _ = (b₁⁻¹ * γ₀ * σ_loc b₁) * ((σ_loc b₁)⁻¹ * σ_loc γ₀ * σ_loc (σ_loc b₁)) := by
                rw [hσ_idem]; group
            _ = (b₁⁻¹ * γ₀ * σ_loc b₁) * σ_loc (b₁⁻¹ * γ₀ * σ_loc b₁) := by
                rw [← map_inv σ_loc b₁, ← map_mul σ_loc, ← map_mul σ_loc]
        let A := b₁⁻¹ * γ₀ * σ_loc b₁
        rw [heq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        have hA_le : ∀ a b : Fin 2, Valued.v (A.1 a b) ≤ WithZero.exp (N : ℤ) :=
          (hN A hM_q_mem).1
        have hσA_le : ∀ a b : Fin 2, Valued.v ((σ_loc A).1 a b) ≤ WithZero.exp (N : ℤ) := by
          intro a b
          change Valued.v (σ (A.1 a b)) ≤ WithZero.exp (N : ℤ)
          rw [hσv]; exact hA_le a b
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;>
          · rw [map_mul, show M2 = (N : ℤ) + (N : ℤ) by omega, WithZero.exp_add]
            exact mul_le_mul' (hA_le _ _) (hσA_le _ _)
      let y₁ : (New.LocField w)ˣ := Units.mk0 (b₁.1 0 0) hb₁_00_ne
      let y₂ : (New.LocField w)ˣ := Units.mk0 (b₁.1 1 1) hb₁_11_ne
      let x₀ : New.LocField w := b₁.1 0 1
      have hy₂_v : Valued.v (y₂ : New.LocField w) = WithZero.exp (-(ε₂ : ℤ)) := by
        change Valued.v (b₁.1 1 1) = _
        rw [hb₁_11_eq, Units.val_pow_eq_pow_val, map_mul, map_pow, hπv, hu₂_v, mul_one,
          ← WithZero.exp_nsmul]; simp
      have hb1_inv : b₁⁻¹.1 = !![(y₁⁻¹ : (New.LocField w)ˣ).1,
          -x₀ * (y₁⁻¹ : (New.LocField w)ˣ).1 * (y₂⁻¹ : (New.LocField w)ˣ).1;
          0, (y₂⁻¹ : (New.LocField w)ˣ).1] := by
        have hmul : b₁.1 * !![(y₁⁻¹ : (New.LocField w)ˣ).1,
            -x₀ * (y₁⁻¹ : (New.LocField w)ˣ).1 * (y₂⁻¹ : (New.LocField w)ˣ).1;
            0, (y₂⁻¹ : (New.LocField w)ˣ).1] = 1 := by
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁_10, y₁, y₂, x₀,
              Units.val_inv_eq_inv_val]
          · exact mul_inv_cancel₀ hb₁_00_ne
          · field_simp [hb₁_00_ne, hb₁_11_ne]; ring
          · exact mul_inv_cancel₀ hb₁_11_ne
        calc b₁⁻¹.1 = b₁⁻¹.1 * 1 := (Matrix.mul_one _).symm
          _ = b₁⁻¹.1 * (b₁.1 * _) := by rw [hmul]
          _ = (b₁⁻¹.1 * b₁.1) * _ := by rw [Matrix.mul_assoc]
          _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      have h10_entry : (b₁⁻¹ * ι_loc δ₀ * b₁).1 1 0 =
          (y₁ : New.LocField w) * (y₂ : New.LocField w)⁻¹ := by
        rw [Units.val_mul, Units.val_mul, hb1_inv, hδ₀_eq]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁_10, y₁, y₂, Units.val_inv_eq_inv_val, mul_comm]
      have h01_entry : (b₁⁻¹ * ι_loc δ₀ * b₁).1 0 1 =
          ((y₂ : New.LocField w) * (y₁ : New.LocField w)⁻¹) *
            (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2) := by
        rw [Units.val_mul, Units.val_mul, hb1_inv, hδ₀_eq]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0, y₁, y₂, x₀]
        field_simp [hb₁_00_ne, hb₁_11_ne]
        ring
      have hy_ratio_le : Valued.v ((y₁ : New.LocField w) * (y₂ : New.LocField w)⁻¹) ≤ WithZero.exp M2 := by
        rw [← h10_entry]; exact hconj_bound 1 0
      have hy₁_le : Valued.v (y₁ : New.LocField w) ≤ WithZero.exp U_hi := by
        calc Valued.v (y₁ : New.LocField w)
            = Valued.v ((y₁ : New.LocField w) * (y₂ : New.LocField w)⁻¹) * Valued.v (y₂ : New.LocField w) := by
              rw [map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr y₂.ne_zero),
                mul_one]
          _ ≤ WithZero.exp M2 * 1 := by
              refine mul_le_mul' hy_ratio_le ?_
              rw [hy₂_v]; exact WithZero.exp_le_exp.mpr (by omega)
          _ = WithZero.exp U_hi := by simp [U_hi]
      have h01_le : Valued.v (((y₂ : New.LocField w) * (y₁ : New.LocField w)⁻¹) *
          (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2)) ≤ WithZero.exp M2 := by
        rw [← h01_entry]; exact hconj_bound 0 1
      have hge_ιΔ : Valued.v (ι Δ) ≤ Valued.v (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2) := by
        rw [Valuation.map_sub_swap]
        exact val_sq_sub_nonsquare_ge w h2w hιΔ_ne hιΔ_ns _
      have hy₁_ge : WithZero.exp L_lo ≤ Valued.v (y₁ : New.LocField w) := by
        have h1 : Valued.v (y₂ : New.LocField w) * Valued.v (ι Δ) *
            (Valued.v (y₁ : New.LocField w))⁻¹ ≤ WithZero.exp M2 := by
          calc Valued.v (y₂ : New.LocField w) * Valued.v (ι Δ) * (Valued.v (y₁ : New.LocField w))⁻¹
              = (Valued.v (y₂ : New.LocField w) * (Valued.v (y₁ : New.LocField w))⁻¹) * Valued.v (ι Δ) := by
                rw [mul_right_comm]
            _ ≤ (Valued.v (y₂ : New.LocField w) * (Valued.v (y₁ : New.LocField w))⁻¹) *
                  Valued.v (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2) :=
                mul_le_mul_of_nonneg_left hge_ιΔ zero_le
            _ = Valued.v (((y₂ : New.LocField w) * (y₁ : New.LocField w)⁻¹) *
                  (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2)) := by
                rw [map_mul, map_mul, map_inv₀]
            _ ≤ WithZero.exp M2 := h01_le
        have h2 := mul_le_mul_of_nonneg_right h1 (zero_le : 0 ≤ Valued.v (y₁ : New.LocField w))
        rw [mul_assoc, inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr y₁.ne_zero), mul_one,
          hy₂_v, ← hk_ιΔ] at h2
        calc WithZero.exp L_lo
            ≤ (WithZero.exp (-(ε₂ : ℤ)) * k_ιΔ) * WithZero.exp (-M2) := by
              have hε_le1 : -(1 : ℤ) ≤ -(ε₂ : ℤ) := by rcases hε₂ with rfl | rfl <;> omega
              simp only [WithZero.exp, ← WithZero.coe_mul, WithZero.coe_le_coe]
              change Multiplicative.ofAdd L_lo ≤
                Multiplicative.ofAdd (-(ε₂ : ℤ)) * k_ιΔ * Multiplicative.ofAdd (-M2)
              rw [← Multiplicative.toAdd_le, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
                toAdd_ofAdd]
              dsimp only [L_lo]; omega
          _ ≤ Valued.v (y₁ : New.LocField w) := by
              calc (WithZero.exp (-(ε₂ : ℤ)) * k_ιΔ) * WithZero.exp (-M2)
                  ≤ (WithZero.exp M2 * Valued.v (y₁ : New.LocField w)) * WithZero.exp (-M2) :=
                    mul_le_mul_of_nonneg_right h2 zero_le
                _ = Valued.v (y₁ : New.LocField w) := by
                    rw [mul_right_comm, ← WithZero.exp_add]; simp
      have hdiff_le : Valued.v (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2) ≤
          WithZero.exp (2 * M2) := by
        calc Valued.v (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2)
            = Valued.v ((y₁ : New.LocField w) * (y₂ : New.LocField w)⁻¹) *
                Valued.v (((y₂ : New.LocField w) * (y₁ : New.LocField w)⁻¹) *
                  (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2)) := by
              rw [← map_mul]; congr 1
              field_simp [y₁.ne_zero, y₂.ne_zero]
          _ ≤ WithZero.exp M2 * WithZero.exp M2 := mul_le_mul' hy_ratio_le h01_le
          _ = WithZero.exp (2 * M2) := by rw [← WithZero.exp_add]; congr 1; omega
      have hιΔ_le : Valued.v (ι Δ) ≤ WithZero.exp (2 * M2) := hge_ιΔ.trans hdiff_le
      have hx_sq_le : Valued.v ((x₀ * (y₂ : New.LocField w)⁻¹) ^ 2) ≤ WithZero.exp (2 * M2) := by
        rw [show (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2 =
            ι Δ - (ι Δ - (x₀ * (y₂ : New.LocField w)⁻¹) ^ 2) by ring, sub_eq_add_neg]
        exact (Valuation.map_add _ _ _).trans (max_le hιΔ_le (by rwa [Valuation.map_neg]))
      have hxy₂_le : Valued.v (x₀ * (y₂ : New.LocField w)⁻¹) ≤ WithZero.exp M2 :=
        val_sq_le_exp hx_sq_le
      have hx₀_le : Valued.v x₀ ≤ WithZero.exp M2 := by
        calc Valued.v x₀ = Valued.v (x₀ * (y₂ : New.LocField w)⁻¹) * Valued.v (y₂ : New.LocField w) := by
              rw [map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr y₂.ne_zero),
                mul_one]
          _ ≤ WithZero.exp M2 * 1 := by
              refine mul_le_mul' hxy₂_le ?_
              rw [hy₂_v]; exact WithZero.exp_le_exp.mpr (by omega)
          _ = WithZero.exp M2 := mul_one _
      obtain ⟨m₁, v₁, hv₁_v, hy₁_eq⟩ := val_unit_decomp w y₁
      have hm₁_mem : m₁ ∈ Finset.Icc (-U_hi) (-L_lo) := by
        have hv_y1 : Valued.v (y₁ : New.LocField w) = WithZero.exp (-m₁) := by
          rw [hy₁_eq, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
            New.v_uniformizer w, hv₁_v, mul_one, ← WithZero.exp_zsmul]
          simp
        rw [hv_y1] at hy₁_ge hy₁_le
        rw [WithZero.exp_le_exp] at hy₁_ge hy₁_le
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let v₂ : (New.LocField w)ˣ := u_π ^ ε₂ * u₂
      have hv₂_v : Valued.v (v₂ : New.LocField w) = 1 := by
        dsimp only [v₂]
        rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, huπ_v, one_pow, one_mul,
          hu₂_v]
      have hy₂_w_eq : (y₂ : New.LocField w) =
          (ϖ_w : New.LocField w) ^ ε₂ * (v₂ : New.LocField w) := by
        have : π ^ ε₂ = ϖ_w ^ (ε₂ : ℤ) * u_π ^ ε₂ := by
          rw [zpow_natCast, ← mul_pow]; congr 1
          apply Units.ext; simp [u_π]
        change b₁.1 1 1 = _
        rw [hb₁_11_eq, this]
        simp [v₂, Units.val_mul, zpow_natCast, mul_assoc]
      let x_fin : New.LocField w := x₀ * (v₂ : New.LocField w)⁻¹
      have hx_fin_le : Valued.v x_fin ≤ WithZero.exp B := by
        dsimp only [x_fin]
        rw [map_mul, map_inv₀, hv₂_v, inv_one, mul_one]
        exact hx₀_le.trans (WithZero.exp_le_exp.mpr (by dsimp only [B, M2]; omega))
      have hb₁_split : b₁ = glUpperBot w (ϖ_w ^ m₁) (ϖ_w ^ (ε₂ : ℤ)) x_fin * glDiagUnit w v₁ v₂ := by
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        have hy₁_v : (y₁ : New.LocField w) =
            (ϖ_w : New.LocField w) ^ m₁ * (v₁ : New.LocField w) := by
          simpa [Units.val_mul, Units.val_zpow_eq_zpow_val] using congrArg Units.val hy₁_eq
        fin_cases i <;> fin_cases j <;>
          simp [glUpperBot, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, hb₁_10, x_fin]
        · exact hy₁_v
        · rfl
        · exact hy₂_w_eq
      have hmk : q = DoubleCoset.mk Z_γ K_w
          (P_w * glUpperBot w (ϖ_w ^ m₁) (ϖ_w ^ (ε₂ : ℤ)) x_fin) := by
        have hq_rep : q.out = z * (P_w * glUpperBot w (ϖ_w ^ m₁) (ϖ_w ^ (ε₂ : ℤ)) x_fin) *
            (glDiagUnit w v₁ v₂ * k) := by
          calc q.out = P_w * (b * k) := by rw [← hbk]; group
            _ = (P_w * ι_loc s_v * P_w⁻¹) * (P_w * b₁) * k := by dsimp only [b₁]; group
            _ = z * (P_w * (glUpperBot w (ϖ_w ^ m₁) (ϖ_w ^ (ε₂ : ℤ)) x_fin * glDiagUnit w v₁ v₂)) * k := by
                rw [hb₁_split, ← hz_eq]
            _ = z * (P_w * glUpperBot w (ϖ_w ^ m₁) (ϖ_w ^ (ε₂ : ℤ)) x_fin) * (glDiagUnit w v₁ v₂ * k) := by
                group
        rw [← DoubleCoset.out_eq' q]
        exact DoubleCoset.eq.mpr ⟨z⁻¹, Z_γ.inv_mem hz_mem, (glDiagUnit w v₁ v₂ * k)⁻¹,
          K_w.inv_mem (K_w.mul_mem (glDiagUnit_mem w hv₁_v hv₂_v) hk_mem),
          by rw [hq_rep]; dsimp only [ϖ_w]; group⟩
      exact ⟨m₁, hm₁_mem, (ε₂ : ℤ), by rcases hε₂ with rfl | rfl <;> simp, x_fin, hx_fin_le, hmk⟩

end CentralizerAndFiniteness

section BaseCaseMatching

open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
