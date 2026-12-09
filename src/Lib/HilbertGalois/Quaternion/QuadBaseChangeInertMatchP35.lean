module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP34
public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP30
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

noncomputable def twisted_e1_quot_fib_equiv {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (k u : ℕ) (ϖ_w : (New.LocField w)ˣ) (hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1))
    (α_target : New.LocField w) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let ϖ_w_int : New.LocInt w := ⟨ϖ_w.1, hϖw_v.le.trans (WithZero.exp_le_exp.mpr (by omega))⟩
    let R_full := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ (k + u + 1))).range
    let R_u := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ (u + 1))).range
    let R_k := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ k)).range
    { r : R_full | Valued.v (r.out.1 * σ r.out.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) } ≃
      { p : R_u | Valued.v (p.out.1 * σ p.out.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) } × R_k := by
  intro σ ϖ_w_int R_full R_u R_k
  have hsub_full_u : (AddMonoidHom.mulLeft (ϖ_w_int ^ (k + u + 1))).range ≤
      (AddMonoidHom.mulLeft (ϖ_w_int ^ (u + 1))).range := fun a ha ↦ by
    rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (k + u + 1)] at ha
    rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (u + 1)]
    exact le_trans ha (WithZero.exp_le_exp.mpr (by omega))
  have hwell_u := twisted_e1_well_eq hwσ ϖ_w_int hϖw_v (u + 1) α_target
  have hwell_full (x y : New.LocInt w)
      (hxy : (QuotientAddGroup.mk x : R_full) = QuotientAddGroup.mk y) :
      Valued.v (x.1 * σ x.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) ↔
        Valued.v (y.1 * σ y.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) :=
    hwell_u x y (QuotientAddGroup.eq.mpr (hsub_full_u (QuotientAddGroup.eq.mp hxy)))
  let π : R_full →+ R_u := QuotientAddGroup.map _ _ (AddMonoidHom.id _) hsub_full_u
  have hπ_diff (r : R_full) : Valued.v (r.out.1 - (π r).out.1) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
    have hmk : (QuotientAddGroup.mk r.out : R_u) = π r := by
      conv_rhs => rw [← Quotient.out_eq r]
      rfl
    have hmem := QuotientAddGroup.eq.mp (hmk.trans (Quotient.out_eq (π r)).symm)
    rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (u + 1)] at hmem
    rw [show r.out.1 - (π r).out.1 = -((-r.out + (π r).out).1) by push_cast; ring,
      Valuation.map_neg Valued.v]
    exact hmem
  have hpow1 : ϖ_w.1 ^ (u + 1) * ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ ϖ_w.ne_zero, add_neg_cancel, zpow_zero]
  have hpow1' : ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * ϖ_w.1 ^ (u + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ ϖ_w.ne_zero, neg_add_cancel, zpow_zero]
  refine
    { toFun := fun r ↦
        have hp_ok : Valued.v ((π r.1).out.1 * σ (π r.1).out.1 - α_target) ≤
            WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
          refine (hwell_u (π r.1).out r.1.out ?_).mpr r.2
          apply QuotientAddGroup.eq.mpr
          rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (u + 1),
            show (-(π r.1).out + r.1.out).1 = r.1.out.1 - (π r.1).out.1 from by push_cast; ring]
          exact hπ_diff r.1
        have ht_int : Valued.v (ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r.1.out.1 - (π r.1).out.1)) ≤ 1 := by
          rw [map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
            show -((u + 1 : ℕ) : ℤ) * -1 = ((u + 1 : ℕ) : ℤ) by ring]
          calc WithZero.exp ((u + 1 : ℕ) : ℤ) * Valued.v (r.1.out.1 - (π r.1).out.1)
              ≤ WithZero.exp ((u + 1 : ℕ) : ℤ) * WithZero.exp (-((u + 1 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left (hπ_diff r.1) zero_le
            _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
        ⟨⟨π r.1, hp_ok⟩, QuotientAddGroup.mk ⟨_, ht_int⟩⟩
      invFun := fun ⟨p, t⟩ ↦
        let y : New.LocInt w := p.1.out + ϖ_w_int ^ (u + 1) * t.out
        have hy_ok : Valued.v (y.1 * σ y.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) := by
          refine (hwell_u p.1.out y ?_).mp p.2
          apply QuotientAddGroup.eq.mpr
          rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (u + 1)]
          change Valued.v (-(p.1.out.1) + (p.1.out.1 + ϖ_w.1 ^ (u + 1) * t.out.1)) ≤ _
          rw [show -(p.1.out.1) + (p.1.out.1 + ϖ_w.1 ^ (u + 1) * t.out.1) = ϖ_w.1 ^ (u + 1) * t.out.1 by ring,
            map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
          calc WithZero.exp (((u + 1 : ℕ) : ℤ) * -1) * Valued.v t.out.1
              ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) * 1 :=
                mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) t.out.2 zero_le zero_le
            _ = WithZero.exp (-((u + 1 : ℕ) : ℤ)) := mul_one _
        ⟨QuotientAddGroup.mk y, (hwell_full _ y (Quotient.out_eq _)).mpr hy_ok⟩
      left_inv := fun r ↦ Subtype.ext <| by
        dsimp only
        have ht_int : Valued.v (ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r.1.out.1 - (π r.1).out.1)) ≤ 1 := by
          rw [map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
            show -((u + 1 : ℕ) : ℤ) * -1 = ((u + 1 : ℕ) : ℤ) by ring]
          calc WithZero.exp ((u + 1 : ℕ) : ℤ) * Valued.v (r.1.out.1 - (π r.1).out.1)
              ≤ WithZero.exp ((u + 1 : ℕ) : ℤ) * WithZero.exp (-((u + 1 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_left (hπ_diff r.1) zero_le
            _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
        let t_base : New.LocInt w := ⟨_, ht_int⟩
        let t : R_k := QuotientAddGroup.mk t_base
        have ht_diff : Valued.v (t.out.1 - t_base.1) ≤ WithZero.exp (-(k : ℤ)) := by
          have hmem := QuotientAddGroup.eq.mp (Quotient.out_eq t).symm
          rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v k] at hmem
          rw [show t.out.1 - t_base.1 = (-t_base + t.out).1 by push_cast; ring]
          exact hmem
        conv_rhs => rw [← Quotient.out_eq r.1]
        apply QuotientAddGroup.eq.mpr
        rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (k + u + 1)]
        change Valued.v (-((π r.1).out.1 + ϖ_w.1 ^ (u + 1) * t.out.1) + r.1.out.1) ≤
          WithZero.exp (-((k + u + 1 : ℕ) : ℤ))
        have heq : -((π r.1).out.1 + ϖ_w.1 ^ (u + 1) * t.out.1) + r.1.out.1 =
            -(ϖ_w.1 ^ (u + 1) * (t.out.1 - t_base.1)) := by
          dsimp only [t_base]
          calc -((π r.1).out.1 + ϖ_w.1 ^ (u + 1) * t.out.1) + r.1.out.1
              = -ϖ_w.1 ^ (u + 1) * t.out.1 +
                (ϖ_w.1 ^ (u + 1) * ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ))) * (r.1.out.1 - (π r.1).out.1) := by
                rw [hpow1, one_mul]; ring
            _ = _ := by ring
        rw [heq, Valuation.map_neg Valued.v, map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
        calc WithZero.exp (((u + 1 : ℕ) : ℤ) * -1) * Valued.v (t.out.1 - t_base.1)
            ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) * WithZero.exp (-(k : ℤ)) :=
              mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) ht_diff zero_le zero_le
          _ = WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      right_inv := fun ⟨p, t⟩ ↦ by
        dsimp only
        let y : New.LocInt w := p.1.out + ϖ_w_int ^ (u + 1) * t.out
        let r0 : R_full := QuotientAddGroup.mk y
        have hπ_r0 : π r0 = p.1 := by
          dsimp only [r0, π]
          change (QuotientAddGroup.mk y : R_u) = p.1
          conv_rhs => rw [← Quotient.out_eq p.1]
          apply QuotientAddGroup.eq.mpr
          rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (u + 1)]
          change Valued.v (-(y.1) + p.1.out.1) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ))
          rw [show -(y.1) + p.1.out.1 = -(ϖ_w.1 ^ (u + 1) * t.out.1) by dsimp only [y]; push_cast; ring,
            Valuation.map_neg Valued.v, map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
          calc WithZero.exp (((u + 1 : ℕ) : ℤ) * -1) * Valued.v t.out.1
              ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) * 1 :=
                mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) t.out.2 zero_le zero_le
            _ = WithZero.exp (-((u + 1 : ℕ) : ℤ)) := mul_one _
        refine Prod.ext (Subtype.ext hπ_r0) ?_
        have hsub_r0 : Valued.v (r0.out.1 - y.1) ≤ WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) := by
          have hmem := QuotientAddGroup.eq.mp (Quotient.out_eq r0).symm
          rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (k + u + 1)] at hmem
          rw [show r0.out.1 - y.1 = (-y + r0.out).1 by push_cast; ring]
          exact hmem
        have hp_out_eq : (π r0).out.1 = p.1.out.1 := by rw [hπ_r0]
        conv_rhs => rw [← Quotient.out_eq t]
        apply QuotientAddGroup.eq.mpr
        rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v k]
        have heq : ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - (π r0).out.1) - t.out.1 =
            ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - y.1) := by
          rw [hp_out_eq]
          have hy_eq : y.1 = p.1.out.1 + ϖ_w.1 ^ (u + 1) * t.out.1 := by dsimp only [y]; push_cast; rfl
          calc ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - p.1.out.1) - t.out.1
              = ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - y.1 + ϖ_w.1 ^ (u + 1) * t.out.1) - t.out.1 := by
                rw [hy_eq]; ring
            _ = ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - y.1) +
                (ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * ϖ_w.1 ^ (u + 1)) * t.out.1 - t.out.1 := by ring
            _ = _ := by rw [hpow1', one_mul]; ring
        change Valued.v (-(ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - (π r0).out.1)) + t.out.1) ≤
          WithZero.exp (-(k : ℤ))
        rw [show -(ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - (π r0).out.1)) + t.out.1 =
              -(ϖ_w.1 ^ (-((u + 1 : ℕ) : ℤ)) * (r0.out.1 - (π r0).out.1) - t.out.1) by ring,
          Valuation.map_neg Valued.v, heq, map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul]
        calc WithZero.exp (-((u + 1 : ℕ) : ℤ) * -1) * Valued.v (r0.out.1 - y.1)
            ≤ WithZero.exp ((u + 1 : ℕ) : ℤ) * WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) :=
              mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) hsub_r0 zero_le zero_le
          _ = WithZero.exp (-(k : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega }

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
