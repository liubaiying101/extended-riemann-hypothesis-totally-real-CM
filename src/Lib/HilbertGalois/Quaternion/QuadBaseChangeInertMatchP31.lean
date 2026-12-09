module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP31Aux1
public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma hensel_norm_fiber_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (k : ℕ) (α : New.LocInt (w.below F)) (hα : Valued.v α.1 = 1) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let ϖ_v := New.uniformizer v
    let ϖ_w : New.LocInt w :=
      ⟨ι ϖ_v.1, by change Valued.v (ι ϖ_v.1) ≤ 1; rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]; exact WithZero.exp_le_exp.mpr (by omega)⟩
    let R := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ (k + 1))).range
    Nat.card { q : R | Valued.v (q.out.1 * σ q.out.1 - ι α.1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) } =
      (v.q + 1) * v.q ^ k := by
  intro v ι σ ϖ_v ϖ_w
  have hϖw_def : ϖ_w.1 = ι ϖ_v.1 := rfl
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    rw [hϖw_def, v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hϖw_ne : ϖ_w.1 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hϖw_v; exact WithZero.zero_ne_coe hϖw_v
  have h_wellDef := fun m x y hxy ↦ p31_wellDef hd h2 hσ hwσ hinert ϖ_w hϖw_def α m x y hxy
  have hunit_of_mem := fun m x hx ↦ p31_unit_of_mem hd h2 hσ hwσ hinert α hα m x hx
  induction k with
  | zero => exact p31_base_card hd h2 hσ hwσ hinert ϖ_w hϖw_def α hα
  | succ k ih =>
    let S (m : ℕ) := { q : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ (m + 1))).range |
      Valued.v (q.out.1 * σ q.out.1 - ι α.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) }
    let R_s := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ (k + 2))).range
    let R_k := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ (k + 1))).range
    let Tr := inertResTrace hd h2 hσ hwσ hinert
    have hTr := inertResTrace_surj_and_ker_card hd h2 hσ hwσ hinert
    have hsub_rng : (AddMonoidHom.mulLeft (ϖ_w ^ (k + 2))).range ≤
        (AddMonoidHom.mulLeft (ϖ_w ^ (k + 1))).range := by
      intro a ha
      rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 2)] at ha
      rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 1)]
      exact le_trans ha (WithZero.exp_le_exp.mpr (by omega))
    let π : R_s →+ R_k := QuotientAddGroup.map _ _ (AddMonoidHom.id _) hsub_rng
    have hπ_out (q : R_s) : Valued.v (q.out.1 - (π q).out.1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
      have hmk : (QuotientAddGroup.mk q.out : R_k) = π q := by
        conv_rhs => rw [← Quotient.out_eq q]
        rfl
      have hmem := QuotientAddGroup.eq.mp (hmk.trans (Quotient.out_eq (π q)).symm)
      rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 1)] at hmem
      rw [show q.out.1 - (π q).out.1 = -((-q.out + (π q).out).1) by push_cast; ring,
        Valuation.map_neg Valued.v]
      exact hmem
    let z_lift (r : New.ResField w) : New.LocInt w := (IsLocalRing.residue_surjective r).choose
    have hz_lift (r : New.ResField w) : New.residueOrZero (z_lift r).1 = r := by
      rw [New.residueOrZero_coe]; exact (IsLocalRing.residue_surjective r).choose_spec
    have hstep (p : S k) := p31_norm_step hd h2 hσ hwσ hinert ϖ_w hϖw_def k α hα p
    let c₀_bar (p : S k) : New.ResField v := (hstep p).choose
    let z₀_bar (p : S k) : New.ResField w := (hstep p).choose_spec.choose
    have hz₀_bar (p : S k) : Tr (z₀_bar p) = -(c₀_bar p / New.residueOrZero α.1) :=
      (hstep p).choose_spec.choose_spec.1
    let z₀ (p : S k) : New.LocInt w := z_lift (z₀_bar p)
    have hnorm_step (p : S k) (δ : New.LocInt w) := (hstep p).choose_spec.choose_spec.2 δ
    have hp_of_q (q : S (k + 1)) :
        Valued.v ((π q.1).out.1 * σ (π q.1).out.1 - ι α.1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
      refine (h_wellDef k (π q.1).out q.1.out ?_).mpr (le_trans q.2 (WithZero.exp_le_exp.mpr (by omega)))
      apply QuotientAddGroup.eq.mpr
      rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 1),
        show (-(π q.1).out + q.1.out).1 = q.1.out.1 - (π q.1).out.1 from by push_cast; ring]
      exact hπ_out q.1
    let p_proj (q : S (k + 1)) : S k := ⟨π q.1, hp_of_q q⟩
    have hp_ne (p : S k) : p.1.out.1 ≠ 0 := fun h0 ↦ by
      have := hunit_of_mem k p.1.out p.2; simp [h0] at this
    have hp_inv_int (p : S k) : Valued.v p.1.out.1⁻¹ ≤ 1 := by
      rw [map_inv₀, hunit_of_mem k p.1.out p.2, inv_one]
    let δ_val (q : S (k + 1)) : New.LocField w :=
      ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * (q.1.out.1 - (p_proj q).1.out.1) * (p_proj q).1.out.1⁻¹
    have hδ_int (q : S (k + 1)) : Valued.v (δ_val q) ≤ 1 := by
      dsimp only [δ_val, p_proj]
      rw [map_mul, map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
        show -((k + 1 : ℕ) : ℤ) * -1 = ((k + 1 : ℕ) : ℤ) by ring]
      calc WithZero.exp ((k + 1 : ℕ) : ℤ) * Valued.v (q.1.out.1 - (π q.1).out.1) * Valued.v (π q.1).out.1⁻¹
          ≤ WithZero.exp ((k + 1 : ℕ) : ℤ) * WithZero.exp (-((k + 1 : ℕ) : ℤ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hπ_out q.1) zero_le) (hp_inv_int (p_proj q)) zero_le zero_le
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    let δ_of_q (q : S (k + 1)) : New.LocInt w := ⟨δ_val q, hδ_int q⟩
    have hq_eq (q : S (k + 1)) :
        (p_proj q).1.out.1 + ϖ_w.1 ^ (k + 1) * (δ_of_q q).1 * (p_proj q).1.out.1 = q.1.out.1 := by
      dsimp only [δ_of_q, δ_val]
      have hpow1 : ϖ_w.1 ^ (k + 1) * ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hϖw_ne, add_neg_cancel, zpow_zero]
      calc (p_proj q).1.out.1 + ϖ_w.1 ^ (k + 1) *
            (ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * (q.1.out.1 - (p_proj q).1.out.1) * (p_proj q).1.out.1⁻¹) *
            (p_proj q).1.out.1
          = (p_proj q).1.out.1 + (ϖ_w.1 ^ (k + 1) * ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ))) *
              (q.1.out.1 - (p_proj q).1.out.1) * ((p_proj q).1.out.1⁻¹ * (p_proj q).1.out.1) := by ring
        _ = q.1.out.1 := by rw [hpow1, inv_mul_cancel₀ (hp_ne (p_proj q))]; ring
    let e_step : S (k + 1) ≃ S k × AddMonoidHom.ker Tr :=
      { toFun := fun q ↦
          have htr_δ := (hnorm_step (p_proj q) (δ_of_q q)).2.mp (by rw [hq_eq q]; exact q.2)
          ⟨p_proj q, ⟨New.residueOrZero (δ_of_q q).1 - z₀_bar (p_proj q), by
            rw [AddMonoidHom.mem_ker, map_sub, htr_δ, hz₀_bar (p_proj q), sub_self]⟩⟩
        invFun := fun ⟨p, t⟩ ↦
          let δ : New.LocInt w := z₀ p + z_lift t.1
          let y_val : New.LocField w := p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1
          let y : New.LocInt w := ⟨y_val, (hnorm_step p δ).1⟩
          have hy_ok : Valued.v (y.1 * σ y.1 - ι α.1) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) := by
            rw [(hnorm_step p δ).2]
            change Tr (New.residueOrZero ((z₀ p).1 + (z_lift t.1).1)) = _
            rw [residueOrZero_add_of_le (z₀ p).2 (z_lift t.1).2, hz_lift, hz_lift,
              map_add, hz₀_bar p, AddMonoidHom.mem_ker.mp t.2, add_zero]
          ⟨QuotientAddGroup.mk y, (h_wellDef (k + 1) _ y (Quotient.out_eq _)).mpr hy_ok⟩
        left_inv := fun q ↦ Subtype.ext <| by
          dsimp only
          let p := p_proj q
          let δ := δ_of_q q
          let δ' : New.LocInt w := z₀ p + z_lift (New.residueOrZero δ.1 - z₀_bar p)
          have hdiff_lt : Valued.v (δ'.1 - δ.1) < 1 := by
            refine (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le δ'.2 δ.2)).mp ?_
            rw [residueOrZero_sub_of_le δ'.2 δ.2]
            change New.residueOrZero ((z₀ p).1 + (z_lift (New.residueOrZero δ.1 - z₀_bar p)).1) - New.residueOrZero δ.1 = 0
            rw [residueOrZero_add_of_le (z₀ p).2 (z_lift _).2, hz_lift, hz_lift]
            ring
          have hdiff_le := v_lt_one_iff_le_exp_neg_one.mp hdiff_lt
          conv_rhs => rw [← Quotient.out_eq q.1]
          apply QuotientAddGroup.eq.mpr
          rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 2)]
          change Valued.v (-(p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ'.1 * p.1.out.1) + q.1.out.1) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ))
          rw [show -(p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ'.1 * p.1.out.1) + q.1.out.1 =
              -(ϖ_w.1 ^ (k + 1) * (δ'.1 - δ.1) * p.1.out.1) by rw [← hq_eq q]; ring,
            Valuation.map_neg Valued.v, map_mul, map_mul, map_pow, hϖw_v,
            ← WithZero.exp_nsmul, nsmul_eq_mul]
          calc WithZero.exp (((k + 1 : ℕ) : ℤ) * -1) * Valued.v (δ'.1 - δ.1) * Valued.v p.1.out.1
              ≤ WithZero.exp (((k + 1 : ℕ) : ℤ) * -1) * WithZero.exp (-1) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hdiff_le zero_le) p.1.out.2 zero_le zero_le
            _ = WithZero.exp (-((k + 2 : ℕ) : ℤ)) := by
                rw [mul_one, ← WithZero.exp_add]; congr 1; push_cast; ring
        right_inv := fun ⟨p, t⟩ ↦ by
          dsimp only
          let δ : New.LocInt w := z₀ p + z_lift t.1
          let y_val : New.LocField w := p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1
          let y : New.LocInt w := ⟨y_val, (hnorm_step p δ).1⟩
          let q0 : R_s := QuotientAddGroup.mk y
          have hπ_q0 : π q0 = p.1 := by
            dsimp only [q0, π]
            change (QuotientAddGroup.mk y : R_k) = p.1
            conv_rhs => rw [← Quotient.out_eq p.1]
            apply QuotientAddGroup.eq.mpr
            rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 1)]
            rw [show (-y + p.1.out).1 = -(ϖ_w.1 ^ (k + 1) * (δ.1 * p.1.out.1)) by
                  dsimp only [y, y_val]; push_cast; ring,
              Valuation.map_neg Valued.v, map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
            calc WithZero.exp (((k + 1 : ℕ) : ℤ) * -1) * Valued.v (δ.1 * p.1.out.1)
                ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) * 1 :=
                  mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) (by rw [map_mul]; exact mul_le_one' δ.2 p.1.out.2) zero_le zero_le
              _ = WithZero.exp (-((k + 1 : ℕ) : ℤ)) := mul_one _
          refine Prod.ext (Subtype.ext hπ_q0) (Subtype.ext ?_)
          have hsub_q0 : Valued.v (q0.out.1 - y.1) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) := by
            have hmem := QuotientAddGroup.eq.mp (Quotient.out_eq q0).symm
            rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (k + 2)] at hmem
            rw [show q0.out.1 - y.1 = (-y + q0.out).1 by push_cast; ring]
            exact hmem
          have hp_out_eq : (π q0).out.1 = p.1.out.1 := by rw [hπ_q0]
          let δ_out : New.LocField w :=
            ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * (q0.out.1 - (π q0).out.1) * (π q0).out.1⁻¹
          have hδ_diff_lt : Valued.v (δ_out - δ.1) < 1 := by
            dsimp only [δ_out]
            rw [hp_out_eq, show q0.out.1 - p.1.out.1 = (q0.out.1 - y.1) + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1 by
                dsimp only [y, y_val]; ring]
            have hpow1 : ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * ϖ_w.1 ^ (k + 1) = 1 := by
              rw [← zpow_natCast, ← zpow_add₀ hϖw_ne, neg_add_cancel, zpow_zero]
            have h1 : ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * ((q0.out.1 - y.1) + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) *
                p.1.out.1⁻¹ - δ.1 =
                ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * (q0.out.1 - y.1) * p.1.out.1⁻¹ := by
              calc ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * ((q0.out.1 - y.1) + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) * p.1.out.1⁻¹ - δ.1
                  = ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * (q0.out.1 - y.1) * p.1.out.1⁻¹ +
                    (ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * ϖ_w.1 ^ (k + 1)) * δ.1 * (p.1.out.1 * p.1.out.1⁻¹) - δ.1 := by ring
                _ = _ := by rw [hpow1, mul_inv_cancel₀ (hp_ne p)]; ring
            rw [h1, map_mul, map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
              show -((k + 1 : ℕ) : ℤ) * -1 = ((k + 1 : ℕ) : ℤ) by ring]
            calc WithZero.exp ((k + 1 : ℕ) : ℤ) * Valued.v (q0.out.1 - y.1) * Valued.v p.1.out.1⁻¹
                ≤ WithZero.exp ((k + 1 : ℕ) : ℤ) * WithZero.exp (-((k + 2 : ℕ) : ℤ)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsub_q0 zero_le) (hp_inv_int p) zero_le zero_le
              _ < 1 := by rw [mul_one, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
          have hδ_out_int : Valued.v δ_out ≤ 1 := by
            rw [show δ_out = δ.1 + (δ_out - δ.1) by ring]
            exact Valued.v.map_add_le δ.2 hδ_diff_lt.le
          have h0 := (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hδ_out_int δ.2)).mpr hδ_diff_lt
          rw [residueOrZero_sub_of_le hδ_out_int δ.2, sub_eq_zero] at h0
          have h_res_eq : New.residueOrZero δ_out - z₀_bar p = t.1 := by
            rw [h0]; dsimp only [δ, z₀]; push_cast
            rw [residueOrZero_add_of_le (z_lift _).2 (z_lift _).2, hz_lift, hz_lift]; ring
          convert h_res_eq using 2
          congr 1; exact Subtype.ext hπ_q0 }
    change Nat.card (S (k + 1)) = _
    rw [Nat.card_congr e_step, Nat.card_prod, ih, hTr.2.1, mul_assoc, ← pow_succ]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
