module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP39
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP42Aux2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP40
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

lemma ell_e2_hensel_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m s₀ : ℕ) (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hq₀ : Valued.v q₀ = WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1))
    (ha₀_le : Valued.v a₀ ≤ WithZero.exp (-(m : ℤ)))
    (hb₀_v : Valued.v b₀ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)))
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) rfl q₀ = 0)
    (hnorm_w : ∀ x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
        (New.locMap (algebraMap F (quadExtField F d)) rfl q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2))
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (hy_norm : y_γ * ellSigma hwσ y_γ =
      ⟨New.locMap (algebraMap F (quadExtField F d)) rfl a₀,
        New.locMap (algebraMap F (quadExtField F d)) rfl b₀⟩)
    (hy_nm : Valued.v (ellNm y_γ) = WithZero.exp (-(m : ℤ))) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let K_w := New.localIntGL (Fin 2) w
    let Z_w := ellCentSubgroup hirred_w
    let U_w := Z_w ⊓ K_w
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let h_d (r : ℕ) : GL (Fin 2) (New.LocField w) := diagGL2 1 (ϖ_w ^ r)
    let U_d (r : ℕ) : Subgroup U_w :=
      (Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w
    let γ' := ellToMatGL hirred_w y_γ hy_γ
    ∀ r : ℕ,
      (∑' u : U_w ⧸ U_d r,
        I_fn w m ((u.out.1 * h_d r)⁻¹ * γ' * σ_loc (u.out.1 * h_d r))) =
        (if r ≤ m / 2 then (v.q : ℂ) ^ (2 * r)
        else if m % 2 = 0 ∧ r ≤ m / 2 + s₀ then (v.q : ℂ) ^ (m / 2 + r)
        else 0) ∧
      (m / 2 + s₀ < r → ∀ u : U_w ⧸ U_d r,
        I_fn w m ((u.out.1 * h_d r)⁻¹ * γ' * σ_loc (u.out.1 * h_d r)) = 0) := by
  intro v ι σ σ_loc K_w Z_w U_w ϖ_w h_d U_d γ' r
  have _ := ha₀_le
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hmem_Kw := (ell_Z_closed_and_maxCompact w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w).2.2.2.2
  have huw := ell_e2_uw_quot_props hd h2 hσ hwσ hinert hq₀ hp₀ hirred_w hnorm_w
  let _ (s : ℕ) : (U_d s).Normal := p42_Ud_normal hirred_w s
  let _ : Fintype (New.ResField w) := Fintype.ofFinite _
  have hw_pos : 0 < w.q := by
    rw [← New.card_ResField w, Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hfin_Ud (s : ℕ) : Finite (U_w ⧸ U_d s) :=
    Nat.finite_of_card_ne_zero (by rw [huw.1 s]; exact pow_ne_zero _ hw_pos.ne')
  let _ (s : ℕ) : Fintype (U_w ⧸ U_d s) := Fintype.ofFinite _
  let y_ell := p42_y_ell hwσ hirred_w y_γ hy_γ
  have hy_ell_nm (u : U_w) :=
    (p42_y_ell_props hσ hwσ m p₀ q₀ a₀ b₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm u).2.2.1
  have hy_re_le (u : U_w) :=
    (p42_y_ell_props hσ hwσ m p₀ q₀ a₀ b₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm u).2.2.2.1
  have hy_im_le (u : U_w) :=
    (p42_y_ell_props hσ hwσ m p₀ q₀ a₀ b₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm u).2.2.2.2
  have hI_iff (t : ℕ) (u : U_w) :
      I_fn w m ((u.1 * h_d t)⁻¹ * γ' * σ_loc (u.1 * h_d t)) = 1 ↔
        Valued.v (y_ell u).im ≤ WithZero.exp (-(t : ℤ)) :=
    p42_I_iff hd h2 hσ hwσ hinert m p₀ q₀ a₀ b₀ hq₀ hp₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm t u
  have hy_wellDef (t : ℕ) (u₁ u₂ : U_w) (hu : u₁⁻¹ * u₂ ∈ U_d t) :
      Valued.v (y_ell u₁).im ≤ WithZero.exp (-((m / 2 + t : ℕ) : ℤ)) ↔
        Valued.v (y_ell u₂).im ≤ WithZero.exp (-((m / 2 + t : ℕ) : ℤ)) := by
    let h : U_w := u₁⁻¹ * u₂
    have hu₂ : u₂ = u₁ * h := by dsimp only [h]; group
    have h_ell_mem : h.1⁻¹ * σ_loc h.1 ∈ U_w := by
      have hK_σ : σ_loc h.1 ∈ K_w := by
        rw [mem_intGL_iff_det_fin2]; have hK := (mem_intGL_iff_det_fin2 w _).mp h.2.2
        refine ⟨fun i j ↦ ?_, ?_⟩
        · change Valued.v (σ (h.1.1 i j)) ≤ 1; rw [v_locSigma F hwσ]; exact hK.1 i j
        · rw [show (σ_loc h.1).1.det = σ h.1.1.det by simp [σ_loc, σ, Matrix.det_fin_two], v_locSigma F hwσ]
          exact hK.2
      exact ⟨Z_w.mul_mem (Z_w.inv_mem h.2.1) (p42_Zw_sigma hσ hwσ hirred_w h.1 h.2.1),
        K_w.mul_mem (K_w.inv_mem h.2.2) hK_σ⟩
    let z_h := p42_toEll p₀ q₀ (h.1⁻¹ * σ_loc h.1)
    have hz_h_re : Valued.v z_h.re = 1 := huw.2.1 ⟨_, h_ell_mem⟩
    have hz_h_im : Valued.v z_h.im ≤ WithZero.exp (-(t : ℤ)) := by
      obtain ⟨hx_h, hx_h_ne, hx_eq⟩ := h.2.1
      have ha_v : Valued.v hx_h.re = 1 := by
        rw [show hx_h.re = h.1.1 0 0 from congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 0 0) (congrArg Units.val hx_eq).symm]
        exact huw.2.1 h
      have hb_v : Valued.v hx_h.im ≤ WithZero.exp (-(t : ℤ)) := by
        rw [show hx_h.im = h.1.1 1 0 from congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 1 0) (congrArg Units.val hx_eq).symm]
        exact (huw.2.2.1 t h).mp hu
      have hnm1 : Valued.v (ellNm hx_h) = 1 := (hmem_Kw hx_h hx_h_ne).mp (hx_eq ▸ h.2.2)
      obtain ⟨y_inv, hy_eq, _⟩ := ellInv_exists hirred_w hx_h_ne
      have hy_val := p42_ell_inv_eq hirred_w hx_h_ne hy_eq
      have hy_inv_ne : y_inv ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hy_eq; exact one_ne_zero (congrArg EllAlg.re hy_eq.symm)
      have hinv_mat : h.1⁻¹ = ellToMatGL hirred_w y_inv hy_inv_ne := by
        rw [hx_eq]; refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← ellToMatGL_mul hirred_w hy_inv_ne hx_h_ne]; apply Units.ext
        change ellToMat (ι p₀) (ι q₀) (y_inv * hx_h) = 1; rw [hy_eq]; exact ellToMat_one _ _
      have him_eq : z_h.im = (ellNm hx_h)⁻¹ * (hx_h.re * σ hx_h.im - hx_h.im * σ hx_h.re) := by
        have hσ_mat : σ_loc h.1 = ellToMatGL hirred_w (ellSigma hwσ hx_h) (ellSigma_ne_zero hσ hwσ hx_h_ne) := by
          rw [hx_eq]; exact ellSigma_toMatGL hσ hwσ hirred_w hx_h hx_h_ne
        have hprod_eq : z_h = y_inv * ellSigma hwσ hx_h := by
          dsimp only [z_h, p42_toEll]
          rw [hinv_mat, hσ_mat, ← ellToMatGL_mul hirred_w hy_inv_ne (ellSigma_ne_zero hσ hwσ hx_h_ne)]; rfl
        rw [hprod_eq, hy_val]
        simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ellSigma, mul_zero,
          sub_zero, zero_mul, add_zero]; ring
      rw [him_eq, map_mul, map_inv₀, hnm1, inv_one, one_mul]
      exact Valued.v.map_sub_le (by rw [map_mul, ha_v, one_mul, v_locSigma F hwσ]; exact hb_v)
        (by rw [map_mul, v_locSigma F hwσ, ha_v, mul_one]; exact hb_v)
    have hdiff_le : Valued.v ((y_ell u₂).im - (y_ell u₁).im * z_h.re) ≤
        WithZero.exp (-((m / 2 + t : ℕ) : ℤ)) := by
      have heq : (y_ell u₂).im - (y_ell u₁).im * z_h.re =
          (y_ell u₁).re * z_h.im + ι p₀ * (y_ell u₁).im * z_h.im := by
        rw [hu₂]; dsimp only [y_ell]; rw [p42_y_mul hσ hwσ hirred_w y_γ hy_γ]
        dsimp only [z_h, σ_loc, σ]; simp; ring
      rw [heq]
      refine Valued.v.map_add_le ?_ ?_
      · rw [map_mul]
        calc Valued.v (y_ell u₁).re * Valued.v z_h.im
            ≤ WithZero.exp (-((m / 2 : ℕ) : ℤ)) * WithZero.exp (-(t : ℤ)) := mul_le_mul (hy_re_le u₁) hz_h_im zero_le zero_le
          _ = WithZero.exp (-((m / 2 + t : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      · rw [map_mul, map_mul]
        calc Valued.v (ι p₀) * Valued.v (y_ell u₁).im * Valued.v z_h.im
            ≤ WithZero.exp (-1) * WithZero.exp (-((m / 2 : ℕ) : ℤ)) * WithZero.exp (-(t : ℤ)) :=
              mul_le_mul (mul_le_mul hιp₀ (hy_im_le u₁) zero_le zero_le) hz_h_im zero_le zero_le
          _ ≤ WithZero.exp (-((m / 2 + t : ℕ) : ℤ)) := by rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp]; omega
    constructor <;> intro hle
    · rw [show (y_ell u₂).im = (y_ell u₁).im * z_h.re + ((y_ell u₂).im - (y_ell u₁).im * z_h.re) by ring]
      exact Valued.v.map_add_le (by rw [map_mul, hz_h_re, mul_one]; exact hle) hdiff_le
    · have h1 : Valued.v ((y_ell u₁).im * z_h.re) ≤ WithZero.exp (-((m / 2 + t : ℕ) : ℤ)) := by
        rw [show (y_ell u₁).im * z_h.re = (y_ell u₂).im - ((y_ell u₂).im - (y_ell u₁).im * z_h.re) by ring]
        exact Valued.v.map_sub_le hle hdiff_le
      rwa [map_mul, hz_h_re, mul_one] at h1
  by_cases hm_odd : m % 2 = 1
  · let k : ℕ := m / 2
    have hm_eq : m = 2 * k + 1 := by omega
    have hy_im_exact (u : U_w) : Valued.v (y_ell u).im = WithZero.exp (-(k : ℤ)) := by
      have hmax := hnorm_w (y_ell u)
      rw [hy_ell_nm u] at hmax
      have hre_ne : Valued.v (y_ell u).re ^ 2 ≠ WithZero.exp (-(m : ℤ)) := by
        rcases eq_or_ne (Valued.v (y_ell u).re) 0 with h0 | hne0
        · rw [h0, zero_pow two_ne_zero]; exact WithZero.exp_ne_zero.symm
        · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
          rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
            ← WithZero.exp_nsmul, nsmul_eq_mul]
          exact mt WithZero.exp_inj.mp (by omega)
      have him_sq : WithZero.exp (-1) * Valued.v (y_ell u).im ^ 2 = WithZero.exp (-(m : ℤ)) := by
        rcases max_choice (Valued.v (y_ell u).re ^ 2) (WithZero.exp (-1) * Valued.v (y_ell u).im ^ 2) with h | h
        · exact absurd (h.symm.trans hmax.symm) hre_ne
        · rw [← h]; exact hmax.symm
      have hne0 : Valued.v (y_ell u).im ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero, mul_zero] at him_sq; exact WithZero.exp_ne_zero him_sq.symm
      obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, WithZero.exp_inj] at him_sq
      exact heb.symm.trans (congrArg WithZero.exp (by omega : Multiplicative.toAdd eb = -(k : ℤ)))
    by_cases hr : r ≤ m / 2
    · refine ⟨?_, fun hgt _ ↦ absurd hgt (by omega)⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, tsum_fintype]
      have h_all1 : ∀ u : U_w ⧸ U_d r,
          I_fn w m ((u.out.1 * h_d r)⁻¹ * γ' * σ_loc (u.out.1 * h_d r)) = 1 := fun u ↦ by
        rw [hI_iff r u.out, hy_im_exact u.out, WithZero.exp_le_exp]; omega
      rw [Finset.sum_congr rfl fun u _ ↦ h_all1 u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, ← Nat.card_eq_fintype_card, huw.1 r, hinert, ← pow_mul]
      norm_cast
    · have h0_all : ∀ u : U_w ⧸ U_d r,
          I_fn w m ((u.out.1 * h_d r)⁻¹ * γ' * σ_loc (u.out.1 * h_d r)) = 0 := fun u ↦ by
        dsimp only [I_fn]
        refine ite_eq_right_iff.mpr fun hc ↦ ?_
        have h1 : I_fn w m ((u.out.1 * h_d r)⁻¹ * γ' * σ_loc (u.out.1 * h_d r)) = 1 := by
          dsimp only [I_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        rw [hI_iff r u.out, hy_im_exact u.out, WithZero.exp_le_exp] at h1
        omega
      refine ⟨?_, fun _ ↦ h0_all⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega), tsum_fintype]
      exact Finset.sum_eq_zero fun u _ ↦ h0_all u
  · let k : ℕ := m / 2
    have hm_even : m % 2 = 0 := by omega
    have hm_eq : m = 2 * k := by omega
    have hy_re_exact (u : U_w) : Valued.v (y_ell u).re = WithZero.exp (-(k : ℤ)) := by
      have hmax := hnorm_w (y_ell u)
      rw [hy_ell_nm u] at hmax
      have him_ne : WithZero.exp (-1) * Valued.v (y_ell u).im ^ 2 ≠ WithZero.exp (-(m : ℤ)) := by
        rcases eq_or_ne (Valued.v (y_ell u).im) 0 with h0 | hne0
        · rw [h0, zero_pow two_ne_zero, mul_zero]; exact WithZero.exp_ne_zero.symm
        · obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
          rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
            ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
          exact mt WithZero.exp_inj.mp (by omega)
      have hre_sq : Valued.v (y_ell u).re ^ 2 = WithZero.exp (-(m : ℤ)) := by
        rcases max_choice (Valued.v (y_ell u).re ^ 2) (WithZero.exp (-1) * Valued.v (y_ell u).im ^ 2) with h | h
        · rw [← h]; exact hmax.symm
        · exact absurd (h.symm.trans hmax.symm) him_ne
      have hne0 : Valued.v (y_ell u).re ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hre_sq; exact WithZero.exp_ne_zero hre_sq.symm
      obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_inj] at hre_sq
      exact hea.symm.trans (congrArg WithZero.exp (by omega : Multiplicative.toAdd ea = -(k : ℤ)))
    by_cases hr : r ≤ k
    · refine ⟨?_, fun hgt _ ↦ absurd hgt (by omega)⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, tsum_fintype]
      have h_all1 : ∀ u : U_w ⧸ U_d r,
          I_fn w m ((u.out.1 * h_d r)⁻¹ * γ' * σ_loc (u.out.1 * h_d r)) = 1 := fun u ↦ by
        rw [hI_iff r u.out]
        exact (hy_im_le u.out).trans (WithZero.exp_le_exp.mpr (by omega))
      rw [Finset.sum_congr rfl fun u _ ↦ h_all1 u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, ← Nat.card_eq_fintype_card, huw.1 r, hinert, ← pow_mul]
      norm_cast
    · have hrt : ∃ t : ℕ, r = k + t ∧ 1 ≤ t := ⟨r - k, by omega, by omega⟩
      obtain ⟨t, rfl, ht1⟩ := hrt
      let S_step (j : ℕ) : Set (U_w ⧸ U_d j) :=
        { q | Valued.v (y_ell q.out).im ≤ WithZero.exp (-((k + j : ℕ) : ℤ)) }
      have hS_step_mem (j : ℕ) (u : U_w) :
          QuotientGroup.mk u ∈ S_step j ↔
            Valued.v (y_ell u).im ≤ WithZero.exp (-((k + j : ℕ) : ℤ)) := by
        rw [Set.mem_ofPred_eq]
        have hrel : ((QuotientGroup.mk u : U_w ⧸ U_d j).out)⁻¹ * u ∈ U_d j := by
          have h1 : (QuotientGroup.mk (QuotientGroup.mk u : U_w ⧸ U_d j).out : U_w ⧸ U_d j) =
              QuotientGroup.mk u := Quotient.out_eq _
          exact QuotientGroup.eq.mp h1
        exact hy_wellDef j _ u (by simpa [← hm_eq] using hrel)
      have h_empty_gt : ∀ j : ℕ, s₀ < j → S_step j = ∅ := fun j hj ↦ by
        rw [Set.eq_empty_iff_forall_notMem]
        intro q hq
        rw [Set.mem_ofPred_eq] at hq
        exact p42_empty_gt hd h2 hσ hwσ hinert k j s₀ hj p₀ q₀ a₀ b₀ hp₀
          (by simpa [hm_eq] using hb₀_v) hirred_w hnorm_w y_γ hy_γ hy_norm
          (by simpa [hm_eq] using hy_nm) q.out (hy_re_exact q.out) hq
      have h_step_card : ∀ j : ℕ, j ≤ s₀ → Nat.card (S_step j) = v.q ^ j := by
        intro j hj
        induction j with
        | zero =>
          have h_univ : S_step 0 = Set.univ := by
            ext q; simp only [Set.mem_univ, iff_true]
            change Valued.v (y_ell q.out).im ≤ WithZero.exp (-((k + 0 : ℕ) : ℤ))
            rw [Nat.add_zero]; exact hy_im_le q.out
          rw [h_univ, Nat.card_congr (Equiv.Set.univ _), huw.1 0, pow_zero, pow_zero]
        | succ j ih =>
          have hsub_j : U_d (j + 1) ≤ U_d j := huw.2.2.2.1 j (j + 1) (by omega)
          let π_j : U_w ⧸ U_d (j + 1) →* U_w ⧸ U_d j := QuotientGroup.map _ _ (MonoidHom.id _) hsub_j
          have hproj (q : S_step (j + 1)) : π_j q.1 ∈ S_step j := by
            have hq_eq : π_j q.1 = QuotientGroup.mk q.1.out := by
              (conv_lhs => rw [← Quotient.out_eq q.1]); rfl
            have hq1 : Valued.v (y_ell q.1.out).im ≤ WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) := q.2
            rw [hq_eq, hS_step_mem j q.1.out]
            exact hq1.trans (WithZero.exp_le_exp.mpr (by omega))
          let proj : S_step (j + 1) → S_step j := fun q ↦ ⟨π_j q.1, hproj q⟩
          have h_fib_card (p : S_step j) :
              Nat.card { q : S_step (j + 1) // proj q = p } = v.q := by
            let u₀ : U_w := p.1.out
            have hy₀_im : Valued.v (y_ell u₀).im ≤ WithZero.exp (-((k + j : ℕ) : ℤ)) := by
              have hp' := p.2; rw [Set.mem_ofPred_eq] at hp'; exact hp'
            have hπ_eval_j (q : U_w ⧸ U_d (j + 1)) : π_j q = QuotientGroup.mk q.out := by
              (conv_lhs => rw [← Quotient.out_eq q]); rfl
            let e_sub : { q : S_step (j + 1) // proj q = p } ≃
                { q : { q : U_w ⧸ U_d (j + 1) // (QuotientGroup.mk q.out : U_w ⧸ U_d j) = QuotientGroup.mk u₀ } //
                  Valued.v (y_ell q.1.out).im ≤ WithZero.exp (-((k + (j + 1) : ℕ) : ℤ)) } :=
              { toFun := fun ⟨⟨q, hqS⟩, hqp⟩ ↦ ⟨⟨q, by
                  have h1 : π_j q = p.1 := congrArg Subtype.val hqp
                  rw [← hπ_eval_j q, h1]; exact (Quotient.out_eq p.1).symm⟩, hqS⟩
                invFun := fun ⟨⟨q, hqp⟩, hqS⟩ ↦ ⟨⟨q, hqS⟩, Subtype.ext (by
                  change π_j q = p.1; rw [hπ_eval_j q, hqp]; exact Quotient.out_eq p.1)⟩
                left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
            rw [Nat.card_congr e_sub]
            exact p42_fib_card hd h2 hσ hwσ hinert k j s₀ hj p₀ q₀ a₀ b₀ hq₀ hp₀
              (by simpa [hm_eq] using hb₀_v) hirred_w hnorm_w y_γ hy_γ hy_norm
              (by simpa [hm_eq] using hy_nm) u₀ (hy_re_exact u₀) hy₀_im
              (fun u₁ u₂ hu ↦ by simpa [hm_eq] using hy_wellDef (j + 1) u₁ u₂ hu)
          let _ : Fintype (S_step (j + 1)) := Fintype.ofFinite _
          let _ : Fintype (S_step j) := Fintype.ofFinite _
          let _ : ∀ p : S_step j, Fintype { q : S_step (j + 1) // proj q = p } := fun _ ↦ Fintype.ofFinite _
          rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_eq_fintype_card,
            Fintype.card_sigma]
          simp only [← Nat.card_eq_fintype_card, h_fib_card]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
            ih (by omega), pow_succ]
      have hsub_kt : U_d (k + t) ≤ U_d t := huw.2.2.2.1 t (k + t) (by omega)
      let π_kt : U_w ⧸ U_d (k + t) →* U_w ⧸ U_d t := QuotientGroup.map _ _ (MonoidHom.id _) hsub_kt
      have hπ_eval (q : U_w ⧸ U_d (k + t)) : π_kt q = QuotientGroup.mk q.out := by
        (conv_lhs => rw [← Quotient.out_eq q]); rfl
      have hI_mem_S (q : U_w ⧸ U_d (k + t)) :
          I_fn w m ((q.out.1 * h_d (k + t))⁻¹ * γ' * σ_loc (q.out.1 * h_d (k + t))) = 1 ↔
            π_kt q ∈ S_step t := by
        rw [hI_iff (k + t) q.out, hπ_eval q, hS_step_mem t q.out]
      by_cases ht_le : t ≤ s₀
      · have h_cond : m % 2 = 0 ∧ k + t ≤ m / 2 + s₀ := ⟨hm_even, by omega⟩
        refine ⟨?_, fun hgt _ ↦ absurd hgt (by omega)⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr,
          ite_eq_left_iff.mpr fun h ↦ absurd h_cond h, tsum_fintype]
        let S_full : Set (U_w ⧸ U_d (k + t)) := { q | π_kt q ∈ S_step t }
        have hsum_card : (∑ q : U_w ⧸ U_d (k + t),
            I_fn w m ((q.out.1 * h_d (k + t))⁻¹ * γ' * σ_loc (q.out.1 * h_d (k + t)))) =
            (Nat.card S_full : ℂ) := by
          have h_ite : ∀ q : U_w ⧸ U_d (k + t),
              I_fn w m ((q.out.1 * h_d (k + t))⁻¹ * γ' * σ_loc (q.out.1 * h_d (k + t))) =
                if q ∈ S_full.toFinset then (1 : ℂ) else 0 := fun q ↦ by
            simp only [Set.mem_toFinset]; dsimp only [I_fn]
            split_ifs with h1 h2 h2
            · rfl
            · exfalso; exact h2 ((hI_mem_S q).mp (by dsimp only [I_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]))
            · exfalso; have := (hI_mem_S q).mpr h2; dsimp only [I_fn] at this
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at this; exact zero_ne_one this
            · rfl
          rw [Finset.sum_congr rfl fun q _ ↦ h_ite q, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card, ← Nat.card_eq_fintype_card]
        have hsurj : Function.Surjective π_kt := fun q ↦ by
          induction q using QuotientGroup.induction_on with | _ x =>
          exact ⟨QuotientGroup.mk x, rfl⟩
        have hker_card : Nat.card (MonoidHom.ker π_kt) = v.q ^ (2 * k) := by
          let _ : Fintype (U_w ⧸ U_d (k + t)) := Fintype.ofFinite _
          let _ : Fintype (U_w ⧸ U_d t) := Fintype.ofFinite _
          have heqv := QuotientGroup.quotientKerEquivOfSurjective π_kt hsurj
          have hidx : (MonoidHom.ker π_kt).index = Nat.card (U_w ⧸ U_d t) :=
            Nat.card_congr heqv.toEquiv
          have hprod := (MonoidHom.ker π_kt).card_mul_index
          rw [hidx, huw.1 (k + t), huw.1 t, hinert, ← pow_mul, ← pow_mul,
            show 2 * (k + t) = 2 * k + 2 * t by omega, pow_add] at hprod
          let _ : Fintype (New.ResField v) := Fintype.ofFinite _
          have hq_pos : 0 < v.q ^ (2 * t) := pow_pos (by
            rw [← New.card_ResField v, Nat.card_eq_fintype_card]; exact Fintype.card_pos) _
          exact Nat.eq_of_mul_eq_mul_right hq_pos hprod
        let proj_kt : S_full → S_step t := fun q ↦ ⟨π_kt q.1, q.2⟩
        have hfib_kt (p : S_step t) :
            Nat.card { q : S_full // proj_kt q = p } = v.q ^ (2 * k) := by
          let q₀ : U_w ⧸ U_d (k + t) := QuotientGroup.mk p.1.out
          have hq₀ : π_kt q₀ = p.1 := Quotient.out_eq p.1
          let e_k : { q : S_full // proj_kt q = p } ≃ MonoidHom.ker π_kt :=
            { toFun := fun q ↦ ⟨q₀⁻¹ * q.1.1, by
                have hqp : π_kt q.1.1 = p.1 := congrArg Subtype.val q.2
                rw [MonoidHom.mem_ker, map_mul, map_inv, hq₀, hqp, inv_mul_cancel]⟩
              invFun := fun z ↦ ⟨⟨q₀ * z.1, by
                change π_kt (q₀ * z.1) ∈ S_step t
                rw [map_mul, hq₀, MonoidHom.mem_ker.mp z.2, mul_one]; exact p.2⟩,
                Subtype.ext (by change π_kt (q₀ * z.1) = p.1; rw [map_mul, hq₀, MonoidHom.mem_ker.mp z.2, mul_one])⟩
              left_inv := fun q ↦ Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _))
              right_inv := fun z ↦ Subtype.ext (inv_mul_cancel_left _ _) }
          rw [Nat.card_congr e_k, hker_card]
        have hS_full_card : Nat.card S_full = v.q ^ (m / 2 + (k + t)) := by
          let _ : Fintype S_full := Fintype.ofFinite _
          let _ : Fintype (S_step t) := Fintype.ofFinite _
          let _ : ∀ p : S_step t, Fintype { q : S_full // proj_kt q = p } := fun _ ↦ Fintype.ofFinite _
          rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj_kt).symm, Nat.card_eq_fintype_card,
            Fintype.card_sigma]
          simp only [← Nat.card_eq_fintype_card, hfib_kt]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
            h_step_card t ht_le, ← pow_add]
          congr 1; omega
        rw [hsum_card, hS_full_card]
        push_cast; rfl
      · have ht_gt : s₀ < t := by omega
        have h0_all : ∀ q : U_w ⧸ U_d (k + t),
            I_fn w m ((q.out.1 * h_d (k + t))⁻¹ * γ' * σ_loc (q.out.1 * h_d (k + t))) = 0 := fun q ↦ by
          dsimp only [I_fn]
          refine ite_eq_right_iff.mpr fun hc ↦ ?_
          have hmem : π_kt q ∈ S_step t := (hI_mem_S q).mp (by dsimp only [I_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h])
          rw [h_empty_gt t ht_gt] at hmem
          exact hmem.elim
        refine ⟨?_, fun _ ↦ h0_all⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega), tsum_fintype]
        exact Finset.sum_eq_zero fun q _ ↦ h0_all q

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
