module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP42Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP40
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP41
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma p42_empty_gt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (k j s₀ : ℕ) (hj : s₀ < j) (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1))
    (hb₀_v : Valued.v b₀ = WithZero.exp (-((2 * k + s₀ : ℕ) : ℤ)))
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (hnorm_w : ∀ x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
        (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2))
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (hy_norm : y_γ * ellSigma hwσ y_γ =
      ⟨New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀,
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀⟩)
    (hy_nm : Valued.v (ellNm y_γ) = WithZero.exp (-((2 * k : ℕ) : ℤ)))
    (u : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w))
    (hy_re_exact : Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u).re = WithZero.exp (-(k : ℤ)))
    (hq : Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u).im ≤ WithZero.exp (-((k + j : ℕ) : ℤ))) :
    False := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιb₀ : Valued.v (ι b₀) = WithZero.exp (-((2 * k + s₀ : ℕ) : ℤ)) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  let y := p42_y_ell hwσ hirred_w y_γ hy_γ u
  have hy_ell_norm := (p42_y_ell_props hσ hwσ (2 * k) p₀ q₀ a₀ b₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm u).2.1
  have him_norm := congrArg EllAlg.im hy_ell_norm
  have heq_im : ι b₀ = y.re * σ y.im + y.im * σ y.re + ι p₀ * y.im * σ y.im := by
    dsimp only [ellSigma, ell_mul_im] at him_norm; rw [← him_norm]
  have hle1 : Valued.v (y.re * σ y.im) ≤ WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
    rw [map_mul, hy_re_exact, v_locSigma F hwσ]
    calc WithZero.exp (-(k : ℤ)) * Valued.v y.im
        ≤ WithZero.exp (-(k : ℤ)) * WithZero.exp (-((k + j : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hq zero_le
      _ = WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  have hle2 : Valued.v (y.im * σ y.re) ≤ WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
    rw [map_mul, v_locSigma F hwσ, hy_re_exact]
    calc Valued.v y.im * WithZero.exp (-(k : ℤ))
        ≤ WithZero.exp (-((k + j : ℕ) : ℤ)) * WithZero.exp (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right hq zero_le
      _ = WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  have hle3 : Valued.v (ι p₀ * y.im * σ y.im) ≤ WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
    rw [map_mul, map_mul, v_locSigma F hwσ]
    calc Valued.v (ι p₀) * Valued.v y.im * Valued.v y.im
        ≤ WithZero.exp (-1) * WithZero.exp (-((k + j : ℕ) : ℤ)) * WithZero.exp (-((k + j : ℕ) : ℤ)) :=
          mul_le_mul (mul_le_mul hιp₀ hq zero_le zero_le) hq zero_le zero_le
      _ ≤ WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
          rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp]; omega
  have h_rhs_le : Valued.v (ι b₀) ≤ WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
    rw [heq_im]; exact Valued.v.map_add_le (Valued.v.map_add_le hle1 hle2) hle3
  rw [hιb₀, WithZero.exp_le_exp] at h_rhs_le; omega

lemma p42_fib_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (k j s₀ : ℕ) (hj : j + 1 ≤ s₀) (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hq₀ : Valued.v q₀ = WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1))
    (hb₀_v : Valued.v b₀ = WithZero.exp (-((2 * k + s₀ : ℕ) : ℤ)))
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (hnorm_w : ∀ x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
        (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2))
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (hy_norm : y_γ * ellSigma hwσ y_γ =
      ⟨New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀,
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀⟩)
    (hy_nm : Valued.v (ellNm y_γ) = WithZero.exp (-((2 * k : ℕ) : ℤ)))
    (u₀ : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w))
    (hy₀_re : Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u₀).re = WithZero.exp (-(k : ℤ)))
    (hy₀_im : Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u₀).im ≤ WithZero.exp (-((k + j : ℕ) : ℤ)))
    (hy_wellDef : ∀ u₁ u₂ : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w),
      u₁⁻¹ * u₂ ∈ (ellCentSubgroup hirred_w ⊓ (New.localIntGL (Fin 2) w).map
        (MulAut.conj (diagGL2 (1 : (New.LocField w)ˣ)
          ((Units.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl).toMonoidHom
            (New.uniformizer (w.below F))) ^ (j + 1)))).toMonoidHom).subgroupOf
          (ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w) →
      (Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u₁).im ≤ WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) ↔
        Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u₂).im ≤ WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)))) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let K_w := New.localIntGL (Fin 2) w
    let Z_w := ellCentSubgroup hirred_w
    let U_w := Z_w ⊓ K_w
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let h_d (r : ℕ) : GL (Fin 2) (New.LocField w) := diagGL2 1 (ϖ_w ^ r)
    let U_d (r : ℕ) : Subgroup U_w :=
      (Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w
    Nat.card { q : { q : U_w ⧸ U_d (j + 1) // (QuotientGroup.mk q.out : U_w ⧸ U_d j) = QuotientGroup.mk u₀ } //
      Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ q.1.out).im ≤ WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) } =
      v.q := by
  intro v ι K_w Z_w U_w ϖ_w h_d U_d
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let resSigma := inertResSigma (F := F) hwσ
  let Tr := inertResTrace hd h2 hσ hwσ hinert
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιb₀ : Valued.v (ι b₀) = WithZero.exp (-((2 * k + s₀ : ℕ) : ℤ)) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hmem_Kw := (ell_Z_closed_and_maxCompact w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w).2.2.2.2
  let y₀ := p42_y_ell hwσ hirred_w y_γ hy_γ u₀
  have hy₀_re_ne : y₀.re ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hy₀_re; exact WithZero.exp_ne_zero hy₀_re.symm
  have hϖw_ne : ϖ_w.1 ≠ 0 := ϖ_w.ne_zero
  let denom : New.LocField w := y₀.re * ϖ_w.1 ^ j
  have hdenom_v : Valued.v denom = WithZero.exp (-((k + j : ℕ) : ℤ)) := by
    dsimp only [denom]
    rw [map_mul, map_pow, hy₀_re, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
    congr 1; omega
  let c_val : New.LocField w := y₀.im / denom
  have hc_int : Valued.v c_val ≤ 1 := by
    dsimp only [c_val]; rw [map_div₀, hdenom_v]; exact div_le_one_of_le₀ hy₀_im zero_le
  let c_res : New.ResField w := New.residueOrZero c_val
  have hc_tr : Tr c_res = 0 := by
    have hy_ell_norm := (p42_y_ell_props hσ hwσ (2 * k) p₀ q₀ a₀ b₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm u₀).2.1
    have him_norm := congrArg EllAlg.im hy_ell_norm
    have heq_im : y₀.re * σ y₀.im + y₀.im * σ y₀.re = ι b₀ - ι p₀ * y₀.im * σ y₀.im := by
      have h1 : y₀.re * σ y₀.im + y₀.im * σ y₀.re + ι p₀ * y₀.im * σ y₀.im = ι b₀ := by
        dsimp only [ellSigma, ell_mul_im] at him_norm; rw [← him_norm]
      linear_combination h1
    have hσy₀_re_ne : σ y₀.re ≠ 0 := (map_ne_zero σ).mpr hy₀_re_ne
    have hσd_eq : σ denom = σ y₀.re * ϖ_w.1 ^ j := by dsimp only [denom]; rw [map_mul, map_pow, hσ_ϖw]
    have hσc_eq : σ c_val = σ y₀.im / (σ y₀.re * ϖ_w.1 ^ j) := by dsimp only [c_val]; rw [map_div₀, hσd_eq]
    have hsum_eq : c_val + σ c_val =
        (ι b₀ - ι p₀ * y₀.im * σ y₀.im) / (y₀.re * σ y₀.re * ϖ_w.1 ^ j) := by
      dsimp only [c_val, denom]; rw [hσc_eq]
      have hnum : y₀.im * (σ y₀.re * ϖ_w.1 ^ j) + y₀.re * ϖ_w.1 ^ j * σ y₀.im =
          (ι b₀ - ι p₀ * y₀.im * σ y₀.im) * ϖ_w.1 ^ j := by rw [← heq_im]; ring
      rw [div_add_div _ _ (mul_ne_zero hy₀_re_ne (pow_ne_zero j hϖw_ne))
          (mul_ne_zero hσy₀_re_ne (pow_ne_zero j hϖw_ne)), hnum]
      field_simp [hy₀_re_ne, hσy₀_re_ne, hϖw_ne]
    have hden_v : Valued.v (y₀.re * σ y₀.re * ϖ_w.1 ^ j) =
        WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
      rw [map_mul, map_mul, map_pow, hy₀_re, v_locSigma F hwσ, hy₀_re,
        hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_add]
      congr 1; omega
    have hnum_lt : Valued.v (ι b₀ - ι p₀ * y₀.im * σ y₀.im) <
        WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
      have hb_lt : Valued.v (ι b₀) < WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
        rw [hιb₀, WithZero.exp_lt_exp]; omega
      have hp_lt : Valued.v (ι p₀ * y₀.im * σ y₀.im) <
          WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := by
        rw [map_mul, map_mul, v_locSigma F hwσ]
        calc Valued.v (ι p₀) * Valued.v y₀.im * Valued.v y₀.im
            ≤ WithZero.exp (-1) * WithZero.exp (-((k + j : ℕ) : ℤ)) *
                WithZero.exp (-((k + j : ℕ) : ℤ)) :=
              mul_le_mul (mul_le_mul hιp₀ hy₀_im zero_le zero_le) hy₀_im zero_le zero_le
          _ = WithZero.exp (-1 + -((k + j : ℕ) : ℤ) + -((k + j : ℕ) : ℤ)) := by
              rw [← WithZero.exp_add, ← WithZero.exp_add]
          _ < WithZero.exp (-((2 * k + j : ℕ) : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
      exact max_lt hb_lt hp_lt |> fun hm ↦ lt_of_le_of_lt
        (Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)) hm
    have hsum_lt : Valued.v (c_val + σ c_val) < 1 := by
      rw [hsum_eq, map_div₀, hden_v, div_eq_mul_inv]
      calc Valued.v (ι b₀ - ι p₀ * y₀.im * σ y₀.im) * (WithZero.exp (-((2 * k + j : ℕ) : ℤ)))⁻¹
          < WithZero.exp (-((2 * k + j : ℕ) : ℤ)) * (WithZero.exp (-((2 * k + j : ℕ) : ℤ)))⁻¹ :=
            mul_lt_mul_of_pos_right hnum_lt (inv_pos.mpr (WithZero.pos_iff_ne_zero.mpr WithZero.exp_ne_zero))
        _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
    have hσc_int : Valued.v (σ c_val) ≤ 1 := by rw [v_locSigma F hwσ]; exact hc_int
    have hsum_res : c_res + resSigma c_res = 0 := by
      let c1 : New.LocInt w := ⟨c_val, hc_int⟩
      let c2 : New.LocInt w := ⟨σ c_val, hσc_int⟩
      have h2' : resSigma c_res = New.residueOrZero c2.1 := inertResSigma_residueOrZero hwσ c1
      rw [show c_res = New.residueOrZero c1.1 from rfl, h2', New.residueOrZero_coe c1,
        New.residueOrZero_coe c2, ← map_add, ← New.residueOrZero_coe (c1 + c2)]
      exact (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_add_le hc_int hσc_int)).mpr hsum_lt
    apply (inertResIncl hd h2 hσ hwσ hinert).injective
    rw [inertResTrace_spec, map_zero]; exact hsum_res
  obtain ⟨e_step, he_step⟩ := ell_e2_res_step_equiv hd h2 hσ hwσ hinert hq₀ hp₀ hirred_w hnorm_w j u₀
  have h_cond_iff (δ_bar : New.ResField w) :
      Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (e_step δ_bar).1.out).im ≤
          WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) ↔
        c_res + (resSigma δ_bar - δ_bar) = 0 := by
    obtain ⟨δ, hδ_res, hxδ, hxUδ, he_eq⟩ := he_step δ_bar
    let g_δ : U_w := ⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hxδ, hxUδ⟩
    have hrel : (((e_step δ_bar).1.out)⁻¹ * (u₀ * g_δ) : U_w) ∈ U_d (j + 1) := by
      have hmk : QuotientGroup.mk ((e_step δ_bar).1.out) = (e_step δ_bar).1 := Quotient.out_eq _
      exact QuotientGroup.eq.mp (hmk.trans he_eq)
    have hmem_iff : Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (e_step δ_bar).1.out).im ≤
          WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) ↔
        Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im ≤
          WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) :=
      hy_wellDef _ _ hrel
    rw [hmem_iff]
    let x_δ : EllAlg (ι p₀) (ι q₀) := ⟨1, ϖ_w.1 ^ j * δ.1⟩
    have hnm_diff : Valued.v (ellNm x_δ - 1) ≤ WithZero.exp (-1) := by
      have heq : ellNm x_δ - 1 = ι p₀ * (ϖ_w.1 ^ j * δ.1) + ι q₀ * (ϖ_w.1 ^ j * δ.1) ^ 2 := by
        simp [x_δ, ellNm]; ring
      rw [heq]
      refine Valued.v.map_add_le ?_ ?_
      · rw [map_mul, map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
        calc Valued.v (ι p₀) * (WithZero.exp ((j : ℤ) * -1) * Valued.v δ.1)
            ≤ WithZero.exp (-1) * (1 * 1) :=
              mul_le_mul hιp₀ (mul_le_mul (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
                δ.2 zero_le zero_le) zero_le zero_le
          _ = WithZero.exp (-1) := mul_one _
      · rw [map_mul, map_pow, map_mul, map_pow, hιq₀, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
        calc WithZero.exp (-1) * (WithZero.exp ((j : ℤ) * -1) * Valued.v δ.1) ^ 2
            ≤ WithZero.exp (-1) * (1 * 1) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (mul_le_mul
                (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) δ.2 zero_le zero_le) 2) zero_le
          _ = WithZero.exp (-1) := by norm_num
    have hnm_v : Valued.v (ellNm x_δ) = 1 := (hmem_Kw x_δ hxδ).mp hxUδ.2
    have hnm_ne : ellNm x_δ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hnm_v; exact zero_ne_one hnm_v
    obtain ⟨y_inv, hy_eq, _⟩ := ellInv_exists hirred_w hxδ
    have hy_val := p42_ell_inv_eq hirred_w hxδ hy_eq
    have hy_inv_ne : y_inv ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hy_eq; exact one_ne_zero (congrArg EllAlg.re hy_eq.symm)
    let z := p42_toEll p₀ q₀ (g_δ.1⁻¹ * σ_loc g_δ.1)
    have hinv_mat : g_δ.1⁻¹ = ellToMatGL hirred_w y_inv hy_inv_ne := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← ellToMatGL_mul hirred_w hy_inv_ne hxδ]; apply Units.ext
      change ellToMat (ι p₀) (ι q₀) (y_inv * x_δ) = 1; rw [hy_eq]; exact ellToMat_one _ _
    have hσ_mat : σ_loc g_δ.1 =
        ellToMatGL hirred_w (ellSigma hwσ x_δ) (ellSigma_ne_zero hσ hwσ hxδ) :=
      ellSigma_toMatGL hσ hwσ hirred_w x_δ hxδ
    have hz_eq : z = y_inv * ellSigma hwσ x_δ := by
      dsimp only [z, p42_toEll]; rw [hinv_mat, hσ_mat, ← ellToMatGL_mul hirred_w hy_inv_ne _]; rfl
    have hσx_re : (ellSigma hwσ x_δ).re = 1 := by simp [ellSigma, x_δ]
    have hσx_im : (ellSigma hwσ x_δ).im = ϖ_w.1 ^ j * σ δ.1 := by
      dsimp only [ellSigma, x_δ]; rw [map_mul, map_pow]; change σ ϖ_w.1 ^ j * σ δ.1 = _; rw [hσ_ϖw]
    have hz_im : z.im = (ellNm x_δ)⁻¹ * (ϖ_w.1 ^ j * (σ δ.1 - δ.1)) := by
      rw [hz_eq, hy_val]
      simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, mul_zero,
        sub_zero, zero_mul, add_zero, hσx_re, hσx_im]
      dsimp only [x_δ]; ring
    have hz_re_sub : z.re - 1 = (ellNm x_δ)⁻¹ * (ι q₀ * (ϖ_w.1 ^ j) ^ 2 * δ.1 * (σ δ.1 - δ.1)) := by
      rw [hz_eq, hy_val]
      simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, mul_zero,
        sub_zero, zero_mul, add_zero, hσx_re, hσx_im]
      have h1 : (1 : New.LocField w) = (ellNm x_δ)⁻¹ * ellNm x_δ := (inv_mul_cancel₀ hnm_ne).symm
      calc (ellNm x_δ)⁻¹ * (x_δ.re + ι p₀ * x_δ.im) * 1 -
            ι q₀ * ((ellNm x_δ)⁻¹ * (-x_δ.im)) * (ϖ_w.1 ^ j * σ δ.1) - 1
          = (ellNm x_δ)⁻¹ * (x_δ.re + ι p₀ * x_δ.im) * 1 -
            ι q₀ * ((ellNm x_δ)⁻¹ * (-x_δ.im)) * (ϖ_w.1 ^ j * σ δ.1) -
            (ellNm x_δ)⁻¹ * ellNm x_δ := by conv_lhs => rhs; rw [h1]
        _ = (ellNm x_δ)⁻¹ * (x_δ.re * 1 + ι p₀ * x_δ.im +
            ι q₀ * x_δ.im * (ϖ_w.1 ^ j * σ δ.1) - ellNm x_δ) := by ring
        _ = (ellNm x_δ)⁻¹ * (ι q₀ * (ϖ_w.1 ^ j) ^ 2 * δ.1 * (σ δ.1 - δ.1)) := by
            congr 1; simp [x_δ, ellNm]; ring
    have hinv_sub_v : Valued.v ((ellNm x_δ)⁻¹ - 1) ≤ WithZero.exp (-1) := by
      rw [show (ellNm x_δ)⁻¹ - 1 = -(ellNm x_δ - 1) / ellNm x_δ by field_simp [hnm_ne]; ring,
        map_div₀, hnm_v, div_one, Valuation.map_neg Valued.v]
      exact hnm_diff
    have hσδ_sub_v : Valued.v (σ δ.1 - δ.1) ≤ 1 :=
      Valued.v.map_sub_le (by rw [v_locSigma F hwσ]; exact δ.2) δ.2
    have hz_im_v : Valued.v z.im ≤ 1 := by
      rw [hz_im, map_mul, map_inv₀, hnm_v, inv_one, one_mul, map_mul, map_pow, hϖw_v,
        ← WithZero.exp_nsmul, nsmul_eq_mul]
      exact mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) hσδ_sub_v
    have hz_re_sub_v : Valued.v (z.re - 1) ≤ WithZero.exp (-1) := by
      rw [hz_re_sub, map_mul, map_inv₀, hnm_v, inv_one, one_mul,
        map_mul, map_mul, map_mul, hιq₀, map_pow, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
      calc WithZero.exp (-1) * WithZero.exp ((j : ℤ) * -1) ^ 2 * Valued.v δ.1 * Valued.v (σ δ.1 - δ.1)
          ≤ WithZero.exp (-1) * 1 ^ 2 * 1 * 1 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ zero_le (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) 2)
              zero_le) δ.2 zero_le zero_le) hσδ_sub_v zero_le zero_le
        _ = WithZero.exp (-1) := by norm_num
    have him_ug : (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom - (c_val + (σ δ.1 - δ.1)) =
        c_val * ((z.re - 1) + ι p₀ * z.im) + (σ δ.1 - δ.1) * ((ellNm x_δ)⁻¹ - 1) := by
      have hy_ug : (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im =
          y₀.re * z.im + y₀.im * (z.re + ι p₀ * z.im) := by
        rw [p42_y_mul hσ hwσ hirred_w y_γ hy_γ]; simp only [ell_mul_im]; dsimp only [y₀, z]; ring
      rw [hy_ug]; dsimp only [c_val, denom]; rw [hz_im]; field_simp [hy₀_re_ne, hϖw_ne]; ring
    have herr_lt : Valued.v ((p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom -
        (c_val + (σ δ.1 - δ.1))) < 1 := by
      rw [him_ug]
      refine lt_of_le_of_lt (Valued.v.map_add_le ?_ ?_) (WithZero.exp_lt_exp.mpr (by omega : (-1 : ℤ) < 0))
      · rw [map_mul]
        calc Valued.v c_val * Valued.v (z.re - 1 + ι p₀ * z.im)
            ≤ 1 * WithZero.exp (-1) := by
              refine mul_le_mul hc_int (Valued.v.map_add_le hz_re_sub_v ?_) zero_le zero_le
              rw [map_mul]
              calc Valued.v (ι p₀) * Valued.v z.im
                  ≤ WithZero.exp (-1) * 1 := mul_le_mul hιp₀ hz_im_v zero_le zero_le
                _ = WithZero.exp (-1) := mul_one _
          _ = WithZero.exp (-1) := one_mul _
      · rw [map_mul]
        calc Valued.v (σ δ.1 - δ.1) * Valued.v ((ellNm x_δ)⁻¹ - 1)
            ≤ 1 * WithZero.exp (-1) := mul_le_mul hσδ_sub_v hinv_sub_v zero_le zero_le
          _ = WithZero.exp (-1) := one_mul _
    have hval_iff : Valued.v ((p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im) ≤
          WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) ↔
        Valued.v ((p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom) < 1 := by
      rw [map_div₀, hdenom_v, div_eq_mul_inv]
      have hexp_pos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-((k + j : ℕ) : ℤ)) :=
        WithZero.pos_iff_ne_zero.mpr WithZero.exp_ne_zero
      have hinv_pos : (0 : WithZero (Multiplicative ℤ)) < (WithZero.exp (-((k + j : ℕ) : ℤ)))⁻¹ :=
        inv_pos.mpr hexp_pos
      have hmul_lt : Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im *
            (WithZero.exp (-((k + j : ℕ) : ℤ)))⁻¹ < 1 ↔
          Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im < WithZero.exp (-((k + j : ℕ) : ℤ)) := by
        constructor <;> intro h
        · have h1 := mul_lt_mul_of_pos_right h hexp_pos
          rwa [mul_assoc, inv_mul_cancel₀ WithZero.exp_ne_zero, mul_one, one_mul] at h1
        · calc Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im *
                (WithZero.exp (-((k + j : ℕ) : ℤ)))⁻¹
              < WithZero.exp (-((k + j : ℕ) : ℤ)) * (WithZero.exp (-((k + j : ℕ) : ℤ)))⁻¹ :=
                mul_lt_mul_of_pos_right h hinv_pos
            _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
      rw [hmul_lt]
      rcases eq_or_ne (Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im) 0 with h0 | hne0
      · simp [h0]
      · obtain ⟨ex, hex⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← hex, show (ex : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ex) from rfl,
          WithZero.exp_le_exp, WithZero.exp_lt_exp]
        omega
    have hcδ_int : Valued.v (c_val + (σ δ.1 - δ.1)) ≤ 1 := Valued.v.map_add_le hc_int hσδ_sub_v
    have hx_int : Valued.v ((p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom) ≤ 1 := by
      rw [show (p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom =
          (c_val + (σ δ.1 - δ.1)) + ((p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom -
            (c_val + (σ δ.1 - δ.1))) by ring]
      exact Valued.v.map_add_le hcδ_int herr_lt.le
    have hres_eq : New.residueOrZero ((p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom) =
        c_res + (resSigma δ_bar - δ_bar) := by
      let e1 : New.LocInt w := ⟨(p42_y_ell hwσ hirred_w y_γ hy_γ (u₀ * g_δ)).im / denom, hx_int⟩
      let e2 : New.LocInt w := ⟨c_val + (σ δ.1 - δ.1), hcδ_int⟩
      have hdiff0 : New.residueOrZero (e1.1 - e2.1) = 0 :=
        (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hx_int hcδ_int)).mpr herr_lt
      have he12 : New.residueOrZero e1.1 = New.residueOrZero e2.1 := by
        rw [New.residueOrZero_coe e1, New.residueOrZero_coe e2]
        rw [show e1.1 - e2.1 = (e1 - e2).1 from rfl, New.residueOrZero_coe (e1 - e2), map_sub] at hdiff0
        exact sub_eq_zero.mp hdiff0
      have hσδ_int : Valued.v (σ δ.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact δ.2
      let d_sig : New.LocInt w := ⟨σ δ.1, hσδ_int⟩
      have hσδ_res : New.residueOrZero d_sig.1 = resSigma δ_bar := by
        rw [← hδ_res]; exact (inertResSigma_residueOrZero hwσ δ).symm
      have he2 : New.residueOrZero e2.1 = c_res + (resSigma δ_bar - δ_bar) := by
        let c1 : New.LocInt w := ⟨c_val, hc_int⟩
        rw [New.residueOrZero_coe e2, show e2 = c1 + (d_sig - δ) from Subtype.ext rfl,
          map_add, map_sub, ← New.residueOrZero_coe c1, ← New.residueOrZero_coe d_sig,
          ← New.residueOrZero_coe δ, hσδ_res, hδ_res]
      exact he12.trans he2
    rw [hval_iff, ← New.residueOrZero_eq_zero_iff_lt hx_int, hres_eq]
  let e_fib : { q : { q : U_w ⧸ U_d (j + 1) // (QuotientGroup.mk q.out : U_w ⧸ U_d j) = QuotientGroup.mk u₀ } //
      Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ q.1.out).im ≤ WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) } ≃
      { δ_bar : New.ResField w // c_res + (resSigma δ_bar - δ_bar) = 0 } :=
    (Equiv.subtypeEquiv e_step fun δ_bar ↦ (h_cond_iff δ_bar).symm).symm
  rw [Nat.card_congr e_fib]
  exact (ell_e2_res_diff_surj_ker hd h2 hσ hwσ hinert c_res hc_tr).2

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
